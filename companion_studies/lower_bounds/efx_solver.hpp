#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <numeric>
#include <random>
#include <vector>

namespace efx {

struct Frac {
    int64_t num;
    int64_t den;

    bool is_inf() const { return den == 0; }

    bool operator<(const Frac& o) const {
        if (is_inf() && o.is_inf()) return false;
        if (is_inf()) return false;
        if (o.is_inf()) return true;
        return (__int128)num * o.den < (__int128)o.num * den;
    }
    bool operator<=(const Frac& o) const {
        return !(o < *this);
    }
    bool operator==(const Frac& o) const {
        if (is_inf() && o.is_inf()) return true;
        if (is_inf() || o.is_inf()) return false;
        return (__int128)num * o.den == (__int128)o.num * den;
    }
    double to_double() const {
        if (is_inf()) return 1e30;
        return (double)num / (double)den;
    }
};

inline int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

inline Frac make_frac(int64_t num, int64_t den, bool clamp_one = true) {
    if (den == 0) return {1, 0};
    if (clamp_one && num <= den) return {1, 1};
    if (num == 0) return {0, 1};
    int64_t g = gcd64(num, den);
    return {num / g, den / g};
}

constexpr int MAX_N = 8;
constexpr int MAX_M = 24;

struct EvalResult {
    Frac opt_alpha;
    std::vector<int> best_assign;  // length m, agent in [0..n-1]
    uint64_t nodes = 0;
    bool exceeded_cutoff = false;
    int count_le = 0;
    double sum_slack = 0.0;
};

struct ChoreType {
    std::array<int64_t, MAX_N> cost{};
    int mult = 0;
    std::vector<int> orig_indices;
};

class ExactSolver {
public:
    // Compute exact minimum alpha-EFX ratio for n x m integer cost matrix C >= 0.
    // If cutoff.den > 0, if any allocation with alpha <= cutoff is found, can stop early if stop_at_cutoff is true!
    // Wait: if we want exact opt_alpha, set stop_at_cutoff = false and cutoff = {1, 0} (INF).
    // If we only want to check whether opt_alpha > target (i.e. return early with exceeded_cutoff=false if an allocation <= target exists),
    // pass cutoff = target and stop_at_cutoff = true.
    static EvalResult solve(int n, int m, const std::vector<std::vector<int64_t>>& C,
                            bool strict_efx0 = true,
                            Frac cutoff = {1, 0},
                            bool stop_at_cutoff = false,
                            int heuristic_restarts = 24,
                            bool clamp_one = true,
                            int count_cap = 0) {
        EvalResult res;
        res.opt_alpha = {1, 0};  // +inf
        res.best_assign.assign(m, 0);

        if (m <= n) {
            // Each chore to a distinct agent: |X_i| <= 1 => alpha = 1 (or 0 unclamped)
            res.opt_alpha = clamp_one ? Frac{1, 1} : Frac{0, 1};
            for (int g = 0; g < m; ++g) res.best_assign[g] = g;
            return res;
        }

        // Check if all entries > 0
        bool all_pos = true;
        for (int i = 0; i < n && all_pos; ++i) {
            for (int g = 0; g < m; ++g) {
                if (C[i][g] <= 0) {
                    all_pos = false;
                    break;
                }
            }
        }

        // 1. Canonicalize agent ordering by grouping identical rows
        std::vector<int> agent_perm(n);
        std::iota(agent_perm.begin(), agent_perm.end(), 0);
        std::sort(agent_perm.begin(), agent_perm.end(), [&](int a, int b) {
            return C[a] < C[b];
        });
        std::vector<std::vector<int64_t>> Cp(n, std::vector<int64_t>(m));
        for (int i = 0; i < n; ++i) Cp[i] = C[agent_perm[i]];

        uint8_t same_as_prev_agent = 0;
        for (int i = 1; i < n; ++i) {
            if (Cp[i] == Cp[i - 1]) same_as_prev_agent |= (1u << (i - 1));
        }

        // 2. Group identical chore columns into ChoreTypes
        std::vector<int> col_order(m);
        std::iota(col_order.begin(), col_order.end(), 0);
        std::sort(col_order.begin(), col_order.end(), [&](int g1, int g2) {
            for (int i = 0; i < n; ++i) {
                if (Cp[i][g1] != Cp[i][g2]) return Cp[i][g1] < Cp[i][g2];
            }
            return false;
        });

        std::vector<ChoreType> types;
        for (int idx = 0; idx < m; ++idx) {
            int g = col_order[idx];
            bool same = false;
            if (!types.empty()) {
                same = true;
                for (int i = 0; i < n; ++i) {
                    if (types.back().cost[i] != Cp[i][g]) {
                        same = false;
                        break;
                    }
                }
            }
            if (same) {
                types.back().mult++;
                types.back().orig_indices.push_back(g);
            } else {
                ChoreType ct;
                for (int i = 0; i < n; ++i) ct.cost[i] = Cp[i][g];
                ct.mult = 1;
                ct.orig_indices.push_back(g);
                types.push_back(std::move(ct));
            }
        }

        // Sort types by descending max cost (then descending sum)
        std::sort(types.begin(), types.end(), [&](const ChoreType& a, const ChoreType& b) {
            int64_t max_a = 0, max_b = 0, sum_a = 0, sum_b = 0;
            for (int i = 0; i < n; ++i) {
                max_a = std::max(max_a, a.cost[i]);
                max_b = std::max(max_b, b.cost[i]);
                sum_a += a.cost[i];
                sum_b += b.cost[i];
            }
            if (max_a != max_b) return max_a > max_b;
            return sum_a > sum_b;
        });

        const int T = (int)types.size();

        // 3. Fast heuristic upper bound on Cp
        std::vector<int> heur_assign(m, 0);
        Frac heur_alpha = run_heuristic(n, m, Cp, strict_efx0, all_pos, heuristic_restarts, heur_assign, clamp_one);

        // Convert heur_assign to best_assign in original agent indices
        auto set_best = [&](const std::vector<int>& perm_assign, Frac alpha) {
            res.opt_alpha = alpha;
            for (int g = 0; g < m; ++g) {
                res.best_assign[g] = agent_perm[perm_assign[g]];
            }
        };
        set_best(heur_assign, heur_alpha);

        if (count_cap == 0) {
            if (stop_at_cutoff && res.opt_alpha <= cutoff) {
                res.exceeded_cutoff = false;
                return res;
            }
            if ((clamp_one && res.opt_alpha == Frac{1, 1}) || res.opt_alpha == Frac{0, 1}) {
                return res;
            }
        }

        // 4. Precompute suffix tables for B&B pruning
        std::vector<int> rem_chores_tbl(T + 1, 0);
        std::vector<std::array<int64_t, MAX_N>> rem_sum_tbl(T + 1);
        // min_res_tbl[t][i][e] = sum of e smallest remaining chore costs for agent i from types t..T-1
        std::vector<std::array<std::array<int64_t, MAX_N + 1>, MAX_N>> min_res_tbl(T + 1);

        for (int t = T - 1; t >= 0; --t) {
            rem_chores_tbl[t] = rem_chores_tbl[t + 1] + types[t].mult;
            for (int i = 0; i < n; ++i) {
                rem_sum_tbl[t][i] = rem_sum_tbl[t + 1][i] + (int64_t)types[t].mult * types[t].cost[i];
            }
        }
        for (int t = 0; t <= T; ++t) {
            for (int i = 0; i < n; ++i) {
                std::vector<int64_t> vals;
                vals.reserve(rem_chores_tbl[t]);
                for (int s = t; s < T; ++s) {
                    for (int c = 0; c < types[s].mult; ++c) vals.push_back(types[s].cost[i]);
                }
                std::sort(vals.begin(), vals.end());
                min_res_tbl[t][i][0] = 0;
                for (int e = 1; e <= n; ++e) {
                    if (e <= (int)vals.size()) {
                        min_res_tbl[t][i][e] = min_res_tbl[t][i][e - 1] + vals[e - 1];
                    } else {
                        min_res_tbl[t][i][e] = std::numeric_limits<int64_t>::max() / 4;
                    }
                }
            }
        }

        // State for B&B
        struct State {
            int64_t cost[MAX_N][MAX_N]{};
            int cnt[MAX_N]{};
            int64_t min_c[MAX_N]{};
            int pos_cnt[MAX_N]{};
            int64_t min_pos_c[MAX_N]{};
        };

        State st;
        for (int i = 0; i < n; ++i) {
            st.min_c[i] = std::numeric_limits<int64_t>::max();
            st.min_pos_c[i] = std::numeric_limits<int64_t>::max();
        }

        // Target threshold for pruning: if stop_at_cutoff, we only care about solutions <= cutoff
        // Wait: if we want exact opt_alpha, our prune target is strictly < res.opt_alpha.
        // If stop_at_cutoff is true, we prune anything that cannot be <= cutoff (actually min(cutoff, strict < best)).
        // To keep code uniform and bug-free:
        // If stop_at_cutoff is true, any branch that MUST have alpha > cutoff can be pruned immediately!
        // Let's track best_type_counts[t][i] so we can reconstruct best_assign if B&B beats heuristic!
        std::vector<std::array<int, MAX_N>> cur_counts(T), best_counts(T);
        bool bnb_improved = false;
        bool abort_search = false;
        uint64_t nodes = 0;

        auto eval_leaf = [&](const State& s) -> Frac {
            Frac worst = clamp_one ? Frac{1, 1} : Frac{0, 1};
            for (int i = 0; i < n; ++i) {
                int c_i = strict_efx0 ? s.cnt[i] : s.pos_cnt[i];
                if (c_i <= 1) continue;
                int64_t m_i = strict_efx0 ? s.min_c[i] : s.min_pos_c[i];
                int64_t R_i = s.cost[i][i] - m_i;
                if (R_i <= 0) continue;
                int64_t min_other = std::numeric_limits<int64_t>::max();
                for (int j = 0; j < n; ++j) {
                    if (j != i && s.cost[i][j] < min_other) min_other = s.cost[i][j];
                }
                if (min_other == 0) return {1, 0};  // +inf
                if (!clamp_one || R_i > min_other) {
                    Frac f = make_frac(R_i, min_other, clamp_one);
                    if (worst < f) worst = f;
                }
            }
            return worst;
        };

        // Check if partial state MUST fail to beat (or match, if stop_at_cutoff) threshold
        auto can_prune = [&](int t, const State& s) -> bool {
            bool use_cutoff = stop_at_cutoff || (count_cap > 0);
            Frac lim = use_cutoff ? cutoff : res.opt_alpha;
            bool need_strict = !use_cutoff;

            int rem = rem_chores_tbl[t];
            int empty_cnt = 0;
            for (int i = 0; i < n; ++i) {
                if (s.cnt[i] == 0) empty_cnt++;
            }
            if (all_pos && !lim.is_inf() && rem < empty_cnt) return true;

            if (lim.is_inf() || (need_strict && lim.num == 0)) return false;

            for (int i = 0; i < n; ++i) {
                int c_i = strict_efx0 ? s.cnt[i] : s.pos_cnt[i];
                if (c_i <= 1) continue;
                int64_t m_i = strict_efx0 ? s.min_c[i] : s.min_pos_c[i];
                int64_t R_i = s.cost[i][i] - m_i;
                if (R_i <= 0) continue;

                // Minimum cost T_need required for EVERY other bundle j != i
                __int128 prod = (__int128)R_i * lim.den;
                int64_t T_need;
                if (need_strict) {
                    // Need R_i / cost[i][j] < lim.num / lim.den <=> cost[i][j] > R_i * lim.den / lim.num
                    T_need = (int64_t)(prod / lim.num) + 1;
                } else {
                    // Need R_i / cost[i][j] <= lim.num / lim.den <=> cost[i][j] >= ceil(R_i * lim.den / lim.num)
                    T_need = (int64_t)((prod + lim.num - 1) / lim.num);
                }

                int64_t rem_s = rem_sum_tbl[t][i];
                int64_t needed_budget = 0;
                for (int j = 0; j < n; ++j) {
                    if (j == i) continue;
                    int64_t cj = s.cost[i][j];
                    if (cj < T_need) {
                        int64_t diff = T_need - cj;
                        needed_budget += diff;
                        // Single-agent upper bound check with empty_other reserved
                        int empty_other = empty_cnt - (s.cnt[j] == 0 ? 1 : 0);
                        int64_t reserve = all_pos ? min_res_tbl[t][i][empty_other] : 0;
                        if (diff > rem_s - reserve) return true;
                    }
                }
                if (needed_budget > rem_s) return true;
                // Also if rem == empty_cnt (and all_pos), non-empty j cannot get any chore!
                if (all_pos && rem == empty_cnt) {
                    for (int j = 0; j < n; ++j) {
                        if (j != i && s.cnt[j] > 0 && s.cost[i][j] < T_need) return true;
                    }
                }
            }
            return false;
        };

        auto dfs = [&](auto& self, int t, const State& s, uint8_t tied) -> void {
            if (abort_search) return;
            nodes++;
            if (t == T) {
                Frac f = eval_leaf(s);
                if (f < res.opt_alpha) {
                    res.opt_alpha = f;
                    best_counts = cur_counts;
                    bnb_improved = true;
                }
                if (count_cap > 0) {
                    if (f <= cutoff) {
                        res.count_le++;
                        res.sum_slack += (cutoff.to_double() - f.to_double());
                        if (res.count_le >= count_cap) abort_search = true;
                    }
                } else {
                    if ((clamp_one && res.opt_alpha == Frac{1, 1}) ||
                        res.opt_alpha == Frac{0, 1} ||
                        (stop_at_cutoff && res.opt_alpha <= cutoff)) {
                        abort_search = true;
                    }
                }
                return;
            }
            if (can_prune(t, s)) return;

            const auto& ct = types[t];
            if (ct.mult == 1) {
                // Single chore: pick agent i with (i == 0 || !(tied & (1<<(i-1))))
                // Heuristic order: try agents with currently smaller cost[i][i] first!
                int order[MAX_N];
                int ocnt = 0;
                for (int i = 0; i < n; ++i) {
                    if (i > 0 && (tied & (1u << (i - 1)))) continue;
                    order[ocnt++] = i;
                }
                std::sort(order, order + ocnt, [&](int a, int b) {
                    int64_t va = s.cost[a][a] + ct.cost[a];
                    int64_t vb = s.cost[b][b] + ct.cost[b];
                    if (va != vb) return va < vb;
                    return s.cnt[a] < s.cnt[b];
                });

                for (int idx = 0; idx < ocnt; ++idx) {
                    if (abort_search) return;
                    int i = order[idx];
                    State ns = s;
                    for (int r = 0; r < n; ++r) ns.cost[r][i] += ct.cost[r];
                    ns.cnt[i] += 1;
                    if (ct.cost[i] < ns.min_c[i]) ns.min_c[i] = ct.cost[i];
                    if (ct.cost[i] > 0) {
                        ns.pos_cnt[i] += 1;
                        if (ct.cost[i] < ns.min_pos_c[i]) ns.min_pos_c[i] = ct.cost[i];
                    }
                    // Update tied mask: for any pair (p, p+1) that was tied, k[p]==k[p+1] stays tied iff neither got the chore!
                    uint8_t ntied = tied;
                    if (i > 0) ntied &= ~(1u << (i - 1));
                    if (i + 1 < n) ntied &= ~(1u << i);
                    cur_counts[t].fill(0);
                    cur_counts[t][i] = 1;
                    self(self, t + 1, ns, ntied);
                }
            } else {
                // Multiple identical chores: enumerate count vectors k[0..n-1] summing to ct.mult
                std::array<int, MAX_N> k{};
                auto enum_k = [&](auto& eself, int i, int rem_m, uint8_t cur_tied) -> void {
                    if (abort_search) return;
                    if (i == n - 1) {
                        if (i > 0 && (cur_tied & (1u << (i - 1))) && rem_m > k[i - 1]) return;
                        k[i] = rem_m;
                        uint8_t ntied = cur_tied;
                        if (i > 0 && (ntied & (1u << (i - 1))) && k[i] != k[i - 1]) {
                            ntied &= ~(1u << (i - 1));
                        }
                        State ns = s;
                        for (int a = 0; a < n; ++a) {
                            if (k[a] == 0) continue;
                            for (int r = 0; r < n; ++r) ns.cost[r][a] += (int64_t)k[a] * ct.cost[r];
                            ns.cnt[a] += k[a];
                            if (ct.cost[a] < ns.min_c[a]) ns.min_c[a] = ct.cost[a];
                            if (ct.cost[a] > 0) {
                                ns.pos_cnt[a] += k[a];
                                if (ct.cost[a] < ns.min_pos_c[a]) ns.min_pos_c[a] = ct.cost[a];
                            }
                        }
                        cur_counts[t] = k;
                        self(self, t + 1, ns, ntied);
                        return;
                    }
                    int hi = rem_m;
                    if (i > 0 && (cur_tied & (1u << (i - 1)))) {
                        hi = std::min(hi, k[i - 1]);
                    }
                    for (int val = 0; val <= hi; ++val) {
                        k[i] = val;
                        uint8_t ntied = cur_tied;
                        if (i > 0 && (ntied & (1u << (i - 1))) && k[i] != k[i - 1]) {
                            ntied &= ~(1u << (i - 1));
                        }
                        eself(eself, i + 1, rem_m - val, ntied);
                        if (abort_search) return;
                    }
                };
                enum_k(enum_k, 0, ct.mult, tied);
            }
        };

        dfs(dfs, 0, st, same_as_prev_agent);
        res.nodes = nodes;
        if (bnb_improved) {
            std::vector<int> perm_assign(m, 0);
            for (int t = 0; t < T; ++t) {
                int pos = 0;
                for (int a = 0; a < n; ++a) {
                    for (int c = 0; c < best_counts[t][a]; ++c) {
                        perm_assign[types[t].orig_indices[pos++]] = a;
                    }
                }
            }
            for (int g = 0; g < m; ++g) {
                res.best_assign[g] = agent_perm[perm_assign[g]];
            }
        }
        res.exceeded_cutoff = (stop_at_cutoff || count_cap > 0) && (cutoff < res.opt_alpha);
        return res;
    }

    static Frac fast_heuristic(int n, int m, const std::vector<std::vector<int64_t>>& C,
                               bool strict_efx0 = true, int restarts = 3, bool clamp_one = false) {
        if (m <= n) return clamp_one ? Frac{1, 1} : Frac{0, 1};
        bool all_pos = true;
        for (int i = 0; i < n && all_pos; ++i)
            for (int g = 0; g < m; ++g)
                if (C[i][g] <= 0) { all_pos = false; break; }
        std::vector<int> out(m, 0);
        return run_heuristic(n, m, C, strict_efx0, all_pos, restarts, out, clamp_one);
    }

private:
    static Frac eval_assign_full(int n, int m, const std::vector<std::vector<int64_t>>& C,
                                 const std::vector<int>& assign, bool strict_efx0, bool clamp_one) {
        int64_t cost[MAX_N][MAX_N]{};
        int cnt[MAX_N]{};
        int64_t min_c[MAX_N];
        int pos_cnt[MAX_N]{};
        int64_t min_pos_c[MAX_N];
        for (int i = 0; i < n; ++i) {
            min_c[i] = std::numeric_limits<int64_t>::max();
            min_pos_c[i] = std::numeric_limits<int64_t>::max();
        }
        for (int g = 0; g < m; ++g) {
            int a = assign[g];
            cnt[a]++;
            for (int r = 0; r < n; ++r) cost[r][a] += C[r][g];
            if (C[a][g] < min_c[a]) min_c[a] = C[a][g];
            if (C[a][g] > 0) {
                pos_cnt[a]++;
                if (C[a][g] < min_pos_c[a]) min_pos_c[a] = C[a][g];
            }
        }
        Frac worst = clamp_one ? Frac{1, 1} : Frac{0, 1};
        for (int i = 0; i < n; ++i) {
            int ci = strict_efx0 ? cnt[i] : pos_cnt[i];
            if (ci <= 1) continue;
            int64_t mi = strict_efx0 ? min_c[i] : min_pos_c[i];
            int64_t Ri = cost[i][i] - mi;
            if (Ri <= 0) continue;
            int64_t min_other = std::numeric_limits<int64_t>::max();
            for (int j = 0; j < n; ++j) {
                if (j != i && cost[i][j] < min_other) min_other = cost[i][j];
            }
            if (min_other == 0) return {1, 0};
            if (!clamp_one || Ri > min_other) {
                Frac f = make_frac(Ri, min_other, clamp_one);
                if (worst < f) worst = f;
            }
        }
        return worst;
    }

    static Frac run_heuristic(int n, int m, const std::vector<std::vector<int64_t>>& C,
                              bool strict_efx0, bool all_pos, int restarts,
                              std::vector<int>& out_assign, bool clamp_one) {
        std::mt19937_64 rng(42);
        Frac best{1, 0};
        std::vector<int> perm(m);
        std::iota(perm.begin(), perm.end(), 0);
        std::vector<int> cur(m);

        for (int r = 0; r < restarts; ++r) {
            if (r == 0) {
                std::sort(perm.begin(), perm.end(), [&](int a, int b) {
                    int64_t sa = 0, sb = 0;
                    for (int i = 0; i < n; ++i) { sa += C[i][a]; sb += C[i][b]; }
                    return sa > sb;
                });
            } else if (r == 1) {
                std::sort(perm.begin(), perm.end(), [&](int a, int b) {
                    int64_t ma = 0, mb = 0;
                    for (int i = 0; i < n; ++i) { ma = std::max(ma, C[i][a]); mb = std::max(mb, C[i][b]); }
                    return ma > mb;
                });
            } else {
                std::shuffle(perm.begin(), perm.end(), rng);
            }

            // Greedy build
            std::array<int64_t, MAX_N> self_cost{};
            std::array<int, MAX_N> cnt{};
            for (int idx = 0; idx < m; ++idx) {
                int g = perm[idx];
                int best_a = 0;
                int64_t best_sc = std::numeric_limits<int64_t>::max();
                for (int a = 0; a < n; ++a) {
                    if (all_pos && idx < n && cnt[a] > 0) continue;
                    int64_t sc = self_cost[a] + C[a][g];
                    if (sc < best_sc) {
                        best_sc = sc;
                        best_a = a;
                    }
                }
                cur[g] = best_a;
                self_cost[best_a] += C[best_a][g];
                cnt[best_a]++;
            }

            Frac cur_f = eval_assign_full(n, m, C, cur, strict_efx0, clamp_one);
            // Local search: 1-move & 2-swap
            bool improved = true;
            while (improved) {
                improved = false;
                for (int g = 0; g < m; ++g) {
                    int old_a = cur[g];
                    for (int a = 0; a < n; ++a) {
                        if (a == old_a) continue;
                        cur[g] = a;
                        Frac nf = eval_assign_full(n, m, C, cur, strict_efx0, clamp_one);
                        if (nf < cur_f) {
                            cur_f = nf;
                            old_a = a;
                            improved = true;
                        } else {
                            cur[g] = old_a;
                        }
                    }
                }
                if (!improved) {
                    for (int g1 = 0; g1 < m; ++g1) {
                        for (int g2 = g1 + 1; g2 < m; ++g2) {
                            if (cur[g1] == cur[g2]) continue;
                            std::swap(cur[g1], cur[g2]);
                            Frac nf = eval_assign_full(n, m, C, cur, strict_efx0, clamp_one);
                            if (nf < cur_f) {
                                cur_f = nf;
                                improved = true;
                            } else {
                                std::swap(cur[g1], cur[g2]);
                            }
                        }
                    }
                }
            }
            if (cur_f < best) {
                best = cur_f;
                out_assign = cur;
                if ((clamp_one && best == Frac{1, 1}) || best == Frac{0, 1}) break;
            }
        }
        return best;
    }
};

}  // namespace efx
