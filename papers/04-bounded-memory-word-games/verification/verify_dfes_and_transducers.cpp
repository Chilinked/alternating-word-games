// Standalone zero-float C++17 verifier for universal active-subgraph transducer periodicity
// and exhaustive all-k>=2 steady-state matching closures (Theorem 3.3(2)), alongside
// an auxiliary small-q directed feedback edge-set check:
//   - Check 1 (auxiliary): Exhaustive small-q directed feedback edge-set check (q=3,4,5).
//   - Check 2 (Theorem 3.3(2)): Universal Fine-Wilf active-subgraph transducer periodicity and
//              exhaustive all-k>=2 steady-state matching certification for (q,s) = (2,2) [256 machines],
//              (3,2) [46,656 machines], and (2,3) [46,656 machines], plus direct periodicity
//              verification mu_ss(M, k) == mu_ss(M, k + L(M)) across full periods.
// Zero floating-point arithmetic is used in any mathematical calculation or check.

#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <map>
#include <set>
#include <chrono>
#include <cassert>

using namespace std;

static int gcd_int(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}
static int lcm_int(int a, int b) {
    return (a / gcd_int(a, b)) * b;
}
static int N_q_3(int q) {
    return (q > 0) ? (q * q * q + 2 * q) / 3 : 0;
}

// ============================================================================
// CHECK 1: k=3 Exhaustive Small-q Exact DFES & Cycle-Packing Verification
// ============================================================================

struct PackingCheckResult {
    int M_GA;
    int surplus;
    int t3;
    int valid_6;
    int max_edge_mult;
};

static PackingCheckResult check_dfes_packing_graph(int q, const int B_out[5][2]) {
    uint8_t bmat[5][5] = {};
    for (int i = 0; i < q; ++i) {
        bmat[i][B_out[i][0]] = 1;
        bmat[i][B_out[i][1]] = 1;
    }
    uint8_t amat[5][5] = {};
    for (int i = 0; i < q; ++i)
        for (int j = 0; j < q; ++j)
            amat[i][j] = 1 - bmat[i][j];

    // S1 = {i : b_{ii} = 1}, S0 = V \ S1
    int s = 0;
    for (int i = 0; i < q; ++i) s += bmat[i][i];

    int e_S1_S1 = 0;
    for (int i = 0; i < q; ++i) if (bmat[i][i])
        for (int j = 0; j < q; ++j) if (bmat[j][j])
            e_S1_S1 += bmat[i][j];

    int p_all = 0, p_0 = 0;
    for (int i = 0; i < q; ++i)
        for (int j = i + 1; j < q; ++j)
            if (bmat[i][j] && bmat[j][i]) {
                p_all++;
                if (!bmat[i][i] && !bmat[j][j]) p_0++;
            }

    // L1, L2, L2+, L3 and edge usage mask in L(G_A)
    uint8_t in_C123[5][5][5] = {};
    int L1 = 0, L2 = 0, L2p = 0, L3 = 0;
    for (int a = 0; a < q; ++a) {
        if (amat[a][a]) {
            L1++;
            assert(!in_C123[a][a][a]);
            in_C123[a][a][a] = 1;
        }
    }
    for (int a = 0; a < q; ++a) {
        for (int b = a + 1; b < q; ++b) {
            if (amat[a][b] && amat[b][a]) {
                L2++;
                if (amat[a][a] && amat[b][b]) {
                    L2p++;
                    assert(!in_C123[a][a][b] && !in_C123[a][b][a] && !in_C123[b][a][a]);
                    assert(!in_C123[b][b][a] && !in_C123[b][a][b] && !in_C123[a][b][b]);
                    in_C123[a][a][b] = in_C123[a][b][a] = in_C123[b][a][a] = 1;
                    in_C123[b][b][a] = in_C123[b][a][b] = in_C123[a][b][b] = 1;
                } else {
                    assert(!in_C123[a][b][a] && !in_C123[b][a][b]);
                    in_C123[a][b][a] = in_C123[b][a][b] = 1;
                }
            }
        }
    }
    for (int a = 0; a < q; ++a) {
        for (int b = a + 1; b < q; ++b) {
            for (int c = a + 1; c < q; ++c) {
                if (b == c) continue;
                if (amat[a][b] && amat[b][c] && amat[c][a]) {
                    L3++;
                    assert(!in_C123[a][b][c] && !in_C123[b][c][a] && !in_C123[c][a][b]);
                    in_C123[a][b][c] = in_C123[b][c][a] = in_C123[c][a][b] = 1;
                }
            }
        }
    }

    // Directed 3-cycles of distinct vertices in B (canonical: x0 < x1, x0 < x2)
    vector<array<int, 3>> C3B;
    for (int a = 0; a < q; ++a) {
        for (int b = a + 1; b < q; ++b) {
            for (int c = a + 1; c < q; ++c) {
                if (b == c) continue;
                if (bmat[a][b] && bmat[b][c] && bmat[c][a]) {
                    C3B.push_back({a, b, c});
                }
            }
        }
    }
    int t3 = (int)C3B.size();
    int M_GA = L1 + L2 + L2p + L3;
    int surplus = 4 + (s * (s - 1)) / 2 - e_S1_S1 - (p_all - p_0);

    // Verify exact identity and non-negativity + linear bound
    int N_qm2 = N_q_3(q - 2);
    assert(M_GA == N_qm2 + surplus - t3);
    assert(surplus >= 0);
    int lin_def = (4 * q - 7) / 3;
    assert(M_GA >= N_qm2 - lin_def);

    // Check interleaved C1 x C2 6-cycle family in U(G_A)
    int edge_mult[5][5][5] = {};
    int valid_6 = 0;
    for (int i1 = 0; i1 < t3; ++i1) {
        const auto& x = C3B[i1];
        for (int i2 = 0; i2 < t3; ++i2) {
            const auto& y = C3B[i2];
            for (int r = 0; r < 3; ++r) {
                bool ok = true;
                for (int i = 0; i < 3; ++i) {
                    int yi = y[(i + r) % 3];
                    int xm1 = x[(i + 2) % 3];
                    if (!amat[x[i]][yi] || !amat[yi][xm1]) { ok = false; break; }
                }
                if (!ok) continue;
                valid_6++;
                int e6[6];
                for (int i = 0; i < 3; ++i) {
                    int a = x[i], b = y[(i + r) % 3], c = x[(i + 2) % 3];
                    assert(amat[a][b] && amat[b][c] && !in_C123[a][b][c]);
                    e6[2 * i] = (a * 5 + b) * 5 + c;
                    edge_mult[a][b][c]++;
                }
                for (int j = 0; j < 3; ++j) {
                    int a = y[j], b = x[(j - r + 5) % 3], c = y[(j + 2) % 3];
                    assert(amat[a][b] && amat[b][c] && !in_C123[a][b][c]);
                    e6[2 * j + 1] = (a * 5 + b) * 5 + c;
                    edge_mult[a][b][c]++;
                }
                // Verify all 6 edges in the closed walk are pairwise distinct
                for (int u = 0; u < 6; ++u)
                    for (int v = u + 1; v < 6; ++v)
                        assert(e6[u] != e6[v]);
            }
        }
    }
    int max_mult = 0;
    for (int a = 0; a < q; ++a)
        for (int b = 0; b < q; ++b)
            for (int c = 0; c < q; ++c)
                if (edge_mult[a][b][c] > max_mult) max_mult = edge_mult[a][b][c];

    assert(valid_6 >= 3 * t3 * t3 - 34 * t3);
    assert(max_mult <= 16);

    return {M_GA, surplus, t3, valid_6, max_mult};
}

// Exact O(n * 2^n) bitmask DP for DFES(L(G_A)) (n = q*(q-2) <= 15)
static int exact_dfes_line_GA(int q, const int B_out[5][2]) {
    uint8_t amat[5][5];
    for (int i = 0; i < q; ++i)
        for (int j = 0; j < q; ++j)
            amat[i][j] = 1;
    for (int i = 0; i < q; ++i) {
        amat[i][B_out[i][0]] = 0;
        amat[i][B_out[i][1]] = 0;
    }
    vector<pair<int, int>> verts;
    int vid[5][5];
    for (int i = 0; i < 5; ++i) for (int j = 0; j < 5; ++j) vid[i][j] = -1;
    for (int a = 0; a < q; ++a)
        for (int b = 0; b < q; ++b)
            if (amat[a][b]) {
                vid[a][b] = (int)verts.size();
                verts.push_back({a, b});
            }
    int n = (int)verts.size();
    assert(n == q * (q - 2) && n <= 15);
    vector<uint32_t> out_mask(n, 0);
    for (int u = 0; u < n; ++u) {
        int b = verts[u].second;
        for (int c = 0; c < q; ++c) {
            if (amat[b][c]) out_mask[u] |= (1u << vid[b][c]);
        }
    }
    int full = (1 << n);
    vector<int> dp(full, 1000000);
    dp[0] = 0;
    for (int mask = 1; mask < full; ++mask) {
        int best = 1000000;
        uint32_t m = (uint32_t)mask;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            int cost = dp[mask ^ (1 << v)] + __builtin_popcount(out_mask[v] & (uint32_t)mask);
            if (cost < best) best = cost;
        }
        dp[mask] = best;
    }
    return dp[full - 1];
}

static uint64_t canonical_B_code(int q, const int B_out[5][2]) {
    uint8_t bmat[5][5] = {};
    for (int i = 0; i < q; ++i) {
        bmat[i][B_out[i][0]] = 1;
        bmat[i][B_out[i][1]] = 1;
    }
    int perm[5] = {0, 1, 2, 3, 4};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < q; ++i)
            for (int j = 0; j < q; ++j)
                code = (code << 1) | bmat[perm[i]][perm[j]];
        if (code < best) best = code;
    } while (next_permutation(perm, perm + q));
    return best;
}

static void run_check_1() {
    cout << "=== CHECK 1: k=3 Exhaustive Small-q DFES & Packing Verification (q=3,4,5) ===\n";
    for (int q : {3, 4, 5}) {
        vector<pair<int, int>> pairs;
        for (int a = 0; a < q; ++a)
            for (int b = a + 1; b < q; ++b)
                pairs.push_back({a, b});
        int P = (int)pairs.size();
        int total_graphs = 1;
        for (int i = 0; i < q; ++i) total_graphs *= P;

        int N_qm2 = N_q_3(q - 2);
        int min_M = 1000000;
        int dip_count = 0;
        map<uint64_t, array<array<int, 2>, 5>> dip_classes;

        for (int code = 0; code < total_graphs; ++code) {
            int tmp = code;
            int B_out[5][2] = {};
            for (int i = 0; i < q; ++i) {
                int idx = tmp % P; tmp /= P;
                B_out[i][0] = pairs[idx].first;
                B_out[i][1] = pairs[idx].second;
            }
            auto res = check_dfes_packing_graph(q, B_out);
            if (res.M_GA < min_M) min_M = res.M_GA;
            if (res.M_GA < N_qm2) {
                dip_count++;
                uint64_t canon = canonical_B_code(q, B_out);
                if (dip_classes.find(canon) == dip_classes.end()) {
                    array<array<int, 2>, 5> rep = {};
                    for (int i = 0; i < q; ++i) { rep[i][0] = B_out[i][0]; rep[i][1] = B_out[i][1]; }
                    dip_classes[canon] = rep;
                }
            }
        }
        int min_dip_dfes = 1000000;
        for (auto& kv : dip_classes) {
            int B_out[5][2] = {};
            for (int i = 0; i < q; ++i) { B_out[i][0] = kv.second[i][0]; B_out[i][1] = kv.second[i][1]; }
            int dfes = exact_dfes_line_GA(q, B_out);
            if (dfes < min_dip_dfes) min_dip_dfes = dfes;
            assert(dfes >= N_qm2);
        }
        cout << "  q=" << q << ": ALL " << total_graphs << " graphs verified! N_{q-2}(3)=" << N_qm2
             << ", min M(G_A)=" << min_M << ", graphs with M<N_{q-2}(3)=" << dip_count
             << " (" << dip_classes.size() << " iso classes)";
        if (!dip_classes.empty()) cout << ", exact min DFES on dip classes=" << min_dip_dfes;
        cout << "  [PASS]\n";
    }
}

// ============================================================================
// CHECK 2: Universal Transducer Periodicity & All-k>=2 Matching Closures
// ============================================================================

static vector<uint8_t> canon_neck_vec(const uint8_t* u, int k) {
    vector<int> f(2 * k, -1);
    int r = 0;
    for (int j = 1; j < 2 * k; ++j) {
        uint8_t sj = u[j % k];
        int i = f[j - r - 1];
        while (i != -1 && sj != u[(r + i + 1) % k]) {
            if (sj < u[(r + i + 1) % k]) r = j - i - 1;
            i = f[i];
        }
        if (sj != u[(r + i + 1) % k]) {
            if (sj < u[r % k]) r = j;
            f[j - r] = -1;
        } else {
            f[j - r] = i + 1;
        }
    }
    vector<uint8_t> res(k);
    for (int i = 0; i < k; ++i) res[i] = u[(r + i) % k];
    return res;
}

static int max_matching_idx(int n, const vector<pair<int, int>>& edges) {
    if (edges.empty()) return 0;
    assert(n <= 30);
    vector<uint32_t> adj(n, 0);
    for (auto [u, v] : edges) {
        if (u != v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
    }
    vector<uint8_t> vis(n, 0);
    int total = 0;
    for (int i = 0; i < n; ++i) {
        if (vis[i] || adj[i] == 0) continue;
        vector<int> comp, st = {i}; vis[i] = 1;
        while (!st.empty()) {
            int x = st.back(); st.pop_back(); comp.push_back(x);
            for (int y = 0; y < n; ++y)
                if (((adj[x] >> y) & 1) && !vis[y]) { vis[y] = 1; st.push_back(y); }
        }
        int m = (int)comp.size();
        if (m == 2) { total += 1; continue; }
        assert(m <= 20);
        vector<uint32_t> cadj(m, 0);
        for (int a = 0; a < m; ++a)
            for (int b = 0; b < m; ++b)
                if ((adj[comp[a]] >> comp[b]) & 1) cadj[a] |= (1u << b);
        vector<int> memo(1 << m, -1);
        auto solve = [&](auto& self, uint32_t mask) -> int {
            if (!mask) return 0;
            if (memo[mask] != -1) return memo[mask];
            int u = __builtin_ctz(mask);
            uint32_t rest = mask ^ (1u << u);
            int best = self(self, rest);
            uint32_t nbrs = cadj[u] & rest;
            while (nbrs) {
                int v = __builtin_ctz(nbrs);
                best = max(best, 1 + self(self, rest ^ (1u << v)));
                nbrs &= nbrs - 1;
            }
            return memo[mask] = best;
        };
        total += solve(solve, (1u << m) - 1);
    }
    return total;
}

static int ss_matching_exact(int q, int s, const int r[3][3], const int d[3][3], int k) {
    vector<vector<uint8_t>> necks;
    vector<pair<int, int>> edges;
    vector<uint8_t> w(2 * k), u(k), v(k);

    auto get_id = [&](const vector<uint8_t>& vec) -> int {
        for (int idx = 0; idx < (int)necks.size(); ++idx)
            if (necks[idx] == vec) return idx;
        necks.push_back(vec);
        return (int)necks.size() - 1;
    };

    for (int x = 0; x < q; ++x) {
        for (int i = 0; i < s; ++i) {
            for (int j = 0; j < s; ++j) {
                int cx = x, ci = i, cj = j;
                for (int t = 0; t < 2 * k; ++t) {
                    w[t] = (uint8_t)cx;
                    int nx = r[ci][cx], ni = cj, nj = d[ci][cx];
                    cx = nx; ci = ni; cj = nj;
                }
                for (int t = 0; t < k; ++t) { u[t] = w[2 * t]; v[t] = w[2 * t + 1]; }
                int fu[3], fv[3];
                for (int st = 0; st < s; ++st) {
                    int c = st; for (int t = 0; t < k; ++t) c = d[c][u[t]]; fu[st] = c;
                }
                int c2 = i; bool in_u = false;
                for (int t = 0; t < s; ++t) { c2 = fu[c2]; if (c2 == i) { in_u = true; break; } }
                if (!in_u) continue;
                for (int st = 0; st < s; ++st) {
                    int c = st; for (int t = 0; t < k; ++t) c = d[c][v[t]]; fv[st] = c;
                }
                bool in_v[3] = {};
                for (int st = 0; st < s; ++st) {
                    int cc = st; for (int t = 0; t < s; ++t) cc = fv[cc]; in_v[cc] = true;
                }
                bool ok_v = false;
                for (int jp = 0; jp < s; ++jp) {
                    if (!in_v[jp] || fv[jp] != j) continue;
                    int cc = jp; for (int t = 0; t < k - 1; ++t) cc = d[cc][v[t]];
                    if (r[cc][v[k - 1]] == w[0] && d[cc][v[k - 1]] == j) { ok_v = true; break; }
                }
                if (!ok_v) continue;
                auto cu = canon_neck_vec(u.data(), k);
                auto cv = canon_neck_vec(v.data(), k);
                if (cu == cv) continue;
                int idu = get_id(cu);
                int idv = get_id(cv);
                if (idu < idv) edges.push_back({idu, idv});
                else edges.push_back({idv, idu});
            }
        }
    }
    if (edges.empty()) return 0;
    sort(edges.begin(), edges.end());
    edges.erase(unique(edges.begin(), edges.end()), edges.end());
    return max_matching_idx((int)necks.size(), edges);
}

static pair<int, int> compute_k0_and_L(int q, int s, const int r[3][3], const int d[3][3]) {
    int Z = q * s * s;
    int D_s = 1;
    for (int t = 2; t <= s; ++t) D_s = lcm_int(D_s, t);

    int nxt[32];
    for (int x = 0; x < q; ++x)
        for (int i = 0; i < s; ++i)
            for (int j = 0; j < s; ++j) {
                int id = (x * s + i) * s + j;
                nxt[id] = ((r[i][x] * s + j) * s + d[i][x]);
            }

    vector<int> cyc_P;
    int p_max = 0;
    for (int z = 0; z < Z; ++z) {
        int cur = z;
        vector<int> path;
        int pos_in_path[32];
        for (int t = 0; t < Z; ++t) pos_in_path[t] = -1;
        while (pos_in_path[cur] == -1) {
            pos_in_path[cur] = (int)path.size();
            path.push_back(cur);
            cur = nxt[cur];
        }
        int pp = pos_in_path[cur];
        int lc = (int)path.size() - pp;
        if (pp > p_max) p_max = pp;
        int min_v = cur;
        for (int t = pp; t < (int)path.size(); ++t) min_v = min(min_v, path[t]);
        if (z == min_v) cyc_P.push_back(lc / gcd_int(lc, 2));
    }

    int L_lcm = 1, P_single = 1, P_pair = 1;
    for (int a : cyc_P) {
        L_lcm = lcm_int(L_lcm, a);
        P_single = max(P_single, a);
        P_pair = max(P_pair, a);
    }
    for (size_t a = 0; a < cyc_P.size(); ++a)
        for (size_t b = a + 1; b < cyc_P.size(); ++b)
            P_pair = max(P_pair, cyc_P[a] + cyc_P[b] - gcd_int(cyc_P[a], cyc_P[b]));

    int d_max = (p_max + 1) / 2;
    int k0_fw = 2 * d_max + 2 * P_pair - 1;
    int k0_mon = d_max + (s - 1) * P_single + 1;
    int k0 = max({2, k0_fw, k0_mon});
    int L = D_s * L_lcm;
    return {k0, L};
}

static void certify_family(int q, int s, int expected_max, const map<int, int>& expected_dist, int sample_stride) {
    int total_d = 1, total_r = 1;
    for (int i = 0; i < q * s; ++i) { total_d *= s; total_r *= q; }
    int total_machines = total_d * total_r;

    int r[3][3] = {}, d[3][3] = {};
    int global_max = 0, max_L = 0, max_khi = 0;
    int64_t total_evals = 0;
    int64_t period_checks = 0;
    int machines_period_checked = 0;
    map<int, int> dist;
    bool printed_witness = false;

    int mid = 0;
    for (int dcode = 0; dcode < total_d; ++dcode) {
        int tmp = dcode;
        for (int st = 0; st < s; ++st)
            for (int x = 0; x < q; ++x) { d[st][x] = tmp % s; tmp /= s; }
        for (int rcode = 0; rcode < total_r; ++rcode, ++mid) {
            int tmp2 = rcode;
            for (int st = 0; st < s; ++st)
                for (int x = 0; x < q; ++x) { r[st][x] = tmp2 % q; tmp2 /= q; }

            auto [k0, L] = compute_k0_and_L(q, s, r, d);
            int k_hi = k0 + L - 1;
            if (L > max_L) max_L = L;
            if (k_hi > max_khi) max_khi = k_hi;

            vector<int> vals(k_hi + 1, 0);
            int m_max = 0;
            int witness_k = -1;
            for (int k = 2; k <= k_hi; ++k) {
                int m = ss_matching_exact(q, s, r, d, k);
                vals[k] = m;
                total_evals++;
                if (m > m_max) { m_max = m; witness_k = k; }
            }
            dist[m_max]++;
            if (m_max > global_max) global_max = m_max;

            // Direct periodicity verification on ALL maximizers + strided sample (or ALL at (2,2))
            if (m_max == expected_max || (mid % sample_stride == 0)) {
                machines_period_checked++;
                for (int k = k0; k <= k_hi; ++k) {
                    int m2 = ss_matching_exact(q, s, r, d, k + L);
                    assert(m2 == vals[k]);
                    period_checks++;
                }
            }
            if (!printed_witness && m_max == expected_max) {
                printed_witness = true;
                cout << "    witness (mu_ss=" << m_max << " at k=" << witness_k << ", k0=" << k0 << ", L=" << L << "): r=[";
                for (int st = 0; st < s; ++st) {
                    cout << "(";
                    for (int x = 0; x < q; ++x) cout << r[st][x] << (x + 1 < q ? "," : "");
                    cout << ")" << (st + 1 < s ? "," : "");
                }
                cout << "] d=[";
                for (int st = 0; st < s; ++st) {
                    cout << "(";
                    for (int x = 0; x < q; ++x) cout << d[st][x] << (x + 1 < q ? "," : "");
                    cout << ")" << (st + 1 < s ? "," : "");
                }
                cout << "]\n";
            }
        }
    }

    assert(global_max == expected_max);
    assert(dist == expected_dist);
    cout << "  (q=" << q << ", s=" << s << ", ALL " << total_machines << " machines): "
         << "max L(M)=" << max_L << ", max k_hi=" << max_khi << ", evals=" << total_evals
         << ", global max mu_ss=" << global_max << " (vs floor(qs^2/2)=" << (q * s * s) / 2 << ")\n";
    cout << "    dist: ";
    for (auto [val, cnt] : dist) cout << val << ":" << cnt << " ";
    cout << "\n    direct periodicity checks (mu_ss(k) == mu_ss(k+L) on " << machines_period_checked
         << " machines, " << period_checks << " (M,k) pairs): 0 mismatches  [PASS]\n";
}

int main() {
    auto t0 = chrono::steady_clock::now();
    run_check_1();
    cout << "\n=== CHECK 2: Universal Transducer Periodicity & All-k>=2 Matching Closures ===\n";
    certify_family(2, 2, 2, {{0, 164}, {1, 84}, {2, 8}}, 1);
    certify_family(3, 2, 3, {{0, 22678}, {1, 20792}, {2, 2946}, {3, 240}}, 47);
    certify_family(2, 3, 4, {{0, 24342}, {1, 18888}, {2, 2892}, {3, 450}, {4, 84}}, 47);
    auto t1 = chrono::steady_clock::now();
    auto ms = chrono::duration_cast<chrono::milliseconds>(t1 - t0).count();
    cout << "\nALL C++17 ZERO-FLOAT CHECKS PASSED (100% PASS) in " << ms << " ms.\n";
    return 0;
}
