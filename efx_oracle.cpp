#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <vector>

extern "C" {

// Evaluate all 3^m allocations for a 3 x m cost matrix C (row-major: C[i*m + g]).
// Returns:
// - num_efx: number of EFX allocations (within eps = 1e-11 slack tolerance for double screening).
// - out_best_allocs: up to max_k allocations sorted by descending minimum EFX slack
//   (each allocation encoded as base-3 integer in [0, 3^m), or first m digits).
// - out_slacks: the double EFX slack for each returned allocation.
// Also if num_efx == 0, returns the allocation with largest (least negative) slack in out_best_allocs[0].
int find_efx_allocations(
    int m,
    const double* C,
    double eps,
    int max_k,
    int* out_alloc_ints,
    double* out_slacks,
    int* out_num_efx
) {
    int pow3 = 1;
    for (int i = 0; i < m; ++i) pow3 *= 3;

    // Precompute bundle costs and sorted chore costs per (agent, mask) or enumerate allocations directly.
    // Since 3^m <= 59049 (for m=10), direct enumeration with bitmasks or incremental updates is ultra-fast!
    // Wait: we can use subset DP on 2^m masks!
    // For each agent i in {0,1,2} and each subset mask in [0, 2^m):
    //   sum_cost[i][mask] = sum_{g in mask} C[i*m + g]
    //   min_chore[i][mask] = min_{g in mask} C[i*m + g]
    //   tau[i][mask] = (mask == 0) ? 0.0 : sum_cost[i][mask] - min_chore[i][mask]
    // Wait: 2^10 = 1024! Precomputing 3 * 1024 values takes ~3000 ops (~1 microsecond)!
    int pow2 = 1 << m;
    std::vector<double> sum_cost(3 * pow2, 0.0);
    std::vector<double> min_chore(3 * pow2, std::numeric_limits<double>::infinity());
    std::vector<double> tau(3 * pow2, 0.0);

    for (int i = 0; i < 3; ++i) {
        const double* row = C + i * m;
        int base = i * pow2;
        sum_cost[base + 0] = 0.0;
        min_chore[base + 0] = 0.0;
        tau[base + 0] = 0.0;
        for (int mask = 1; mask < pow2; ++mask) {
            int lsb = mask & -mask;
            int g = __builtin_ctz(lsb);
            int prev = mask ^ lsb;
            double s = sum_cost[base + prev] + row[g];
            double mc = (prev == 0) ? row[g] : std::min(min_chore[base + prev], row[g]);
            sum_cost[base + mask] = s;
            min_chore[base + mask] = mc;
            tau[base + mask] = s - mc;
        }
    }

    struct Cand {
        double slack;
        int code;
    };
    std::vector<Cand> efx_cands;
    efx_cands.reserve(256);

    double global_best_slack = -std::numeric_limits<double>::infinity();
    int global_best_code = 0;
    int efx_count = 0;

    // Enumerate all 3^m allocations using recursive Gray-like or simple 3-way recursion.
    // Recursive enumeration builds mask0, mask1, mask2 and base-3 code directly!
    struct Runner {
        int m;
        int pow2;
        const double* sum_cost;
        const double* tau;
        double eps;
        int efx_count = 0;
        double best_slack = -std::numeric_limits<double>::infinity();
        int best_code = 0;
        std::vector<Cand>* cands;

        void dfs(int g, int m0, int m1, int m2, int code, int p3) {
            if (g == m) {
                // Compute slack = min_{i != j} (sum_cost[i, mask_j] - tau[i, mask_i])
                double t0 = tau[0 * pow2 + m0];
                double t1 = tau[1 * pow2 + m1];
                double t2 = tau[2 * pow2 + m2];

                double s01 = sum_cost[0 * pow2 + m1] - t0;
                double s02 = sum_cost[0 * pow2 + m2] - t0;
                double s10 = sum_cost[1 * pow2 + m0] - t1;
                double s12 = sum_cost[1 * pow2 + m2] - t1;
                double s20 = sum_cost[2 * pow2 + m0] - t2;
                double s21 = sum_cost[2 * pow2 + m1] - t2;

                double sl = std::min({s01, s02, s10, s12, s20, s21});
                if (sl > best_slack) {
                    best_slack = sl;
                    best_code = code;
                }
                if (sl >= -eps) {
                    efx_count++;
                    cands->push_back({sl, code});
                }
                return;
            }
            int bit = 1 << g;
            dfs(g + 1, m0 | bit, m1, m2, code + 0 * p3, p3 * 3);
            dfs(g + 1, m0, m1 | bit, m2, code + 1 * p3, p3 * 3);
            dfs(g + 1, m0, m1, m2 | bit, code + 2 * p3, p3 * 3);
        }
    };

    Runner runner{m, pow2, sum_cost.data(), tau.data(), eps, 0,
                  -std::numeric_limits<double>::infinity(), 0, &efx_cands};
    runner.dfs(0, 0, 0, 0, 0, 1);

    *out_num_efx = runner.efx_count;
    if (runner.efx_count == 0) {
        if (max_k > 0) {
            out_alloc_ints[0] = runner.best_code;
            out_slacks[0] = runner.best_slack;
            return 1;
        }
        return 0;
    }

    int k = std::min(max_k, (int)efx_cands.size());
    std::partial_sort(
        efx_cands.begin(),
        efx_cands.begin() + k,
        efx_cands.end(),
        [](const Cand& a, const Cand& b) { return a.slack > b.slack; }
    );
    for (int i = 0; i < k; ++i) {
        out_alloc_ints[i] = efx_cands[i].code;
        out_slacks[i] = efx_cands[i].slack;
    }
    return k;
}

// Also support exact __int128 verification when rows are scaled to integers!
// C128 has 3*m int64_t values (Wait: let's take int64_t values, accumulate in __int128 so zero overflow even for sums of 10 int64s!).
int find_exact_efx_int64(
    int m,
    const int64_t* C,
    int max_k,
    int* out_alloc_ints,
    int* out_num_efx
) {
    int pow2 = 1 << m;
    std::vector<__int128> sum_cost(3 * pow2, 0);
    std::vector<__int128> min_chore(3 * pow2, 0);
    std::vector<__int128> tau(3 * pow2, 0);

    for (int i = 0; i < 3; ++i) {
        const int64_t* row = C + i * m;
        int base = i * pow2;
        sum_cost[base + 0] = 0;
        min_chore[base + 0] = 0;
        tau[base + 0] = 0;
        for (int mask = 1; mask < pow2; ++mask) {
            int lsb = mask & -mask;
            int g = __builtin_ctz(lsb);
            int prev = mask ^ lsb;
            __int128 v = row[g];
            __int128 s = sum_cost[base + prev] + v;
            __int128 mc = (prev == 0) ? v : std::min(min_chore[base + prev], v);
            sum_cost[base + mask] = s;
            min_chore[base + mask] = mc;
            tau[base + mask] = s - mc;
        }
    }

    struct Cand128 {
        __int128 min_slack; // Note: different rows have different scales, only used for relative ranking if desired
        int code;
    };
    std::vector<int> efx_codes;
    efx_codes.reserve(256);

    struct Runner {
        int m;
        int pow2;
        const __int128* sum_cost;
        const __int128* tau;
        std::vector<int>* codes;

        void dfs(int g, int m0, int m1, int m2, int code, int p3) {
            if (g == m) {
                __int128 t0 = tau[0 * pow2 + m0];
                __int128 t1 = tau[1 * pow2 + m1];
                __int128 t2 = tau[2 * pow2 + m2];
                if (t0 <= sum_cost[0 * pow2 + m1] && t0 <= sum_cost[0 * pow2 + m2] &&
                    t1 <= sum_cost[1 * pow2 + m0] && t1 <= sum_cost[1 * pow2 + m2] &&
                    t2 <= sum_cost[2 * pow2 + m0] && t2 <= sum_cost[2 * pow2 + m1]) {
                    codes->push_back(code);
                }
                return;
            }
            int bit = 1 << g;
            dfs(g + 1, m0 | bit, m1, m2, code + 0 * p3, p3 * 3);
            dfs(g + 1, m0, m1 | bit, m2, code + 1 * p3, p3 * 3);
            dfs(g + 1, m0, m1, m2 | bit, code + 2 * p3, p3 * 3);
        }
    };

    Runner runner{m, pow2, sum_cost.data(), tau.data(), &efx_codes};
    runner.dfs(0, 0, 0, 0, 0, 1);

    *out_num_efx = (int)efx_codes.size();
    int k = std::min(max_k, (int)efx_codes.size());
    for (int i = 0; i < k; ++i) {
        out_alloc_ints[i] = efx_codes[i];
    }
    return k;
}

} // extern "C"
