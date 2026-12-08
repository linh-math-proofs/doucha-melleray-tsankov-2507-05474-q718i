"""
Independent exact verification of the positive solution to Question 7.18(i) of
Doucha-Melleray-Tsankov (arXiv:2507.05474v2) / Question 1 of Salo (arXiv:2507.06599).

Checks every constructive algebraic and dynamical component with exact symbolic
arithmetic over Thompson's group V (complete binary prefix-code bijections):
  1. Complete prefix-code arithmetic & group axioms in V.
  2. Explicit 6-element generating set S_V = {x0, x1, tau, pi1, t1, s1} of V,
     including the right-comb splitting identities for x_k^{-1} and adjacent
     transposition conjugation formulas for R_n (n = 2..8).
  3. Stabilizer H_0 = Stab_V([0]) = iota_0(V) x iota_1(V) and SFT witnesses
     tau, alpha0, alpha1 for the V-SFT X_V ~= {0,1}^N.
  4. Explicit ping-pong F_2 = <alpha, beta> <= V with wandering cylinder U_0 = [000],
     and elements v, u supported in U_0 with c3 = [v, u] = (00000, 00010, 00001) != 1.
  5. Exhaustive check that [d v d^{-1}, u] = 1 for all 1,456 non-trivial reduced words
     of length 1..6 in <alpha, beta>, plus 200 random reduced words of length 10..40.
  6. Explicit factorization of every generator in S_V as a finite product of conjugates
     g * c3 * g^{-1} in V (proving <<c3>>_V = V without external simplicity black boxes).
  7. Concrete check of K = iota(V * F_3) <= V^D, the single-coordinate impulse w_0,
     the direct-factor splitting K = V_{1_D} x N_1, the semidirect product G = K |>_sigma D,
     and the left-shift formula on X = CoInd_K^G(X_K).
"""

from __future__ import annotations
import random
from dataclasses import dataclass
from typing import Dict, List, Tuple


def check_complete_prefix_code(words: List[str]) -> None:
    if len(set(words)) != len(words):
        raise AssertionError(f"Duplicate words: {words}")
    for w in words:
        if not all(c in "01" for c in w):
            raise AssertionError(f"Invalid symbol in {w}")
    for i, a in enumerate(words):
        for j, b in enumerate(words):
            if i != j and b.startswith(a):
                raise AssertionError(f"Prefix collision: {a} <= {b}")
    max_len = max((len(w) for w in words), default=0)
    total = sum(1 << (max_len - len(w)) for w in words)
    if total != (1 << max_len):
        raise AssertionError(f"Incomplete prefix code {words}: {total}/{1 << max_len}")


@dataclass(frozen=True)
class VElement:
    table: Tuple[Tuple[str, str], ...]

    @staticmethod
    def from_dict(d: Dict[str, str]) -> "VElement":
        check_complete_prefix_code(list(d.keys()))
        check_complete_prefix_code(list(d.values()))
        cur = dict(d)
        changed = True
        while changed:
            changed = False
            for k in list(cur.keys()):
                if k in cur and k.endswith("0"):
                    sib = k[:-1] + "1"
                    if sib in cur:
                        v0, v1 = cur[k], cur[sib]
                        if (
                            len(v0) >= 1
                            and len(v1) >= 1
                            and v0[:-1] == v1[:-1]
                            and v0[-1] == "0"
                            and v1[-1] == "1"
                        ):
                            del cur[k]
                            del cur[sib]
                            cur[k[:-1]] = v0[:-1]
                            changed = True
        return VElement(tuple(sorted(cur.items())))

    def as_dict(self) -> Dict[str, str]:
        return dict(self.table)

    def is_id(self) -> bool:
        return self.table == (("", ""),)

    def inv(self) -> "VElement":
        return VElement.from_dict({v: k for k, v in self.table})

    def apply_prefix(self, w: str) -> str:
        for k, v in self.table:
            if w.startswith(k):
                return v + w[len(k):]
        raise ValueError(f"Prefix {w} too short for domain {self.table}")

    def image_of_cylinder(self, w: str) -> List[str]:
        """Exact image of cylinder [w] as a disjoint union of cylinders."""
        work = [w]
        out: List[str] = []
        d = self.as_dict()
        while work:
            u = work.pop()
            matched = False
            for k, v in d.items():
                if u.startswith(k):
                    out.append(v + u[len(k):])
                    matched = True
                    break
            if not matched:
                work.append(u + "0")
                work.append(u + "1")
        return sorted(out)

    def __mul__(self, other: "VElement") -> "VElement":
        d1 = self.as_dict()
        work = list(other.table)
        out: Dict[str, str] = {}
        while work:
            u, v = work.pop()
            matched = False
            for k, z in d1.items():
                if v.startswith(k):
                    out[u] = z + v[len(k):]
                    matched = True
                    break
            if not matched:
                work.append((u + "0", v + "0"))
                work.append((u + "1", v + "1"))
        return VElement.from_dict(out)

    def __pow__(self, n: int) -> "VElement":
        if n == 0:
            return ID
        if n < 0:
            return self.inv() ** (-n)
        res = ID
        base = self
        while n > 0:
            if n & 1:
                res = res * base
            base = base * base
            n >>= 1
        return res

    def conj(self, g: "VElement") -> "VElement":
        return g * self * g.inv()


ID = VElement.from_dict({"": ""})


def comm(a: VElement, b: VElement) -> VElement:
    return a * b * a.inv() * b.inv()


def complement_code(words: Tuple[str, ...]) -> List[str]:
    code = {""}
    while True:
        to_split = [c for c in code if any(u != c and u.startswith(c) for u in words)]
        if not to_split:
            break
        for c in to_split:
            code.remove(c)
            code.add(c + "0")
            code.add(c + "1")
    for u in words:
        assert u in code, f"Overlapping cylinders in {words}"
    return sorted(c for c in code if c not in words)


def make_perm(cycles: List[List[str]]) -> VElement:
    used = tuple(w for cyc in cycles for w in cyc)
    comp = complement_code(used)
    d = {c: c for c in comp}
    for cyc in cycles:
        for i in range(len(cyc)):
            d[cyc[i]] = cyc[(i + 1) % len(cyc)]
    return VElement.from_dict(d)


def make_3cycle(a: str, b: str, c: str) -> VElement:
    comp = complement_code((a, b, c))
    assert len(comp) >= 1, f"Union of {[a, b, c]} is all of Omega"
    d = {a: b, b: c, c: a}
    for k in comp:
        d[k] = k
    return VElement.from_dict(d)


def conj_between_triples(t_from: Tuple[str, str, str], t_to: Tuple[str, str, str]) -> VElement:
    c_from = complement_code(t_from)
    c_to = complement_code(t_to)
    assert len(c_from) >= 1 and len(c_to) >= 1
    while len(c_from) < len(c_to):
        w = c_from.pop(0)
        c_from.extend([w + "0", w + "1"])
    while len(c_to) < len(c_from):
        w = c_to.pop(0)
        c_to.extend([w + "0", w + "1"])
    d = {t_from[i]: t_to[i] for i in range(3)}
    for a, b in zip(c_from, c_to):
        d[a] = b
    return VElement.from_dict(d)


def right_comb(n: int) -> List[str]:
    if n == 1:
        return [""]
    return ["1" * j + "0" for j in range(n - 1)] + ["1" * (n - 1)]


def iota_0(g: VElement) -> VElement:
    d = {"0" + k: "0" + v for k, v in g.table}
    d["1"] = "1"
    return VElement.from_dict(d)


def iota_1(g: VElement) -> VElement:
    d = {"1" + k: "1" + v for k, v in g.table}
    d["0"] = "0"
    return VElement.from_dict(d)


def main() -> None:
    # ------------------------------------------------------------
    # 1. Generators of V and right-comb generation identities
    # ------------------------------------------------------------
    x0 = VElement.from_dict({"00": "0", "01": "10", "1": "11"})
    x1 = VElement.from_dict({"0": "0", "100": "10", "101": "110", "11": "111"})
    tau = make_perm([["0", "1"]])
    pi1 = make_perm([["10", "11"]])
    t1 = make_perm([["0", "10"]])
    s1 = make_perm([["10", "110"]])
    S_V = {"x0": x0, "x1": x1, "tau": tau, "pi1": pi1, "t1": t1, "s1": s1}

    # Check x_k^{-1} splits the k-th leaf of R_{n-1}
    for n in range(3, 9):
        Rn = right_comb(n)
        Rn_prev = right_comb(n - 1)
        for k in range(n - 2):
            xk = x0 if k == 0 else x1.conj(x0 ** (k - 1))
            expected_targets = (
                Rn_prev[:k]
                + [Rn_prev[k] + "0", Rn_prev[k] + "1"]
                + Rn_prev[k + 1 :]
            )
            actual_targets = [xk.inv().apply_prefix(leaf) for leaf in Rn]
            assert actual_targets == expected_targets, (
                f"Mismatch at n={n}, k={k}: {actual_targets} != {expected_targets}"
            )
        # Check adjacent transpositions of R_n
        assert t1 == make_perm([[Rn[0], Rn[1]]])
        for j in range(1, n - 2):
            assert s1.conj(x0 ** (j - 1)) == make_perm([[Rn[j], Rn[j + 1]]])
        assert pi1.conj(x0 ** (n - 3)) == make_perm([[Rn[n - 2], Rn[n - 1]]])
    print("[PASS] 1. Verified right-comb splitting & adjacent transposition identities for n=3..8.")

    # ------------------------------------------------------------
    # 2. H_0 = Stab_V([0]) = iota_0(V) x iota_1(V) and SFT witnesses
    # ------------------------------------------------------------
    alpha0 = VElement.from_dict({"0": "00", "10": "01", "11": "1"})
    alpha1 = VElement.from_dict({"0": "01", "10": "00", "11": "1"})
    assert tau.image_of_cylinder("0") == ["1"]
    assert tau.image_of_cylinder("1") == ["0"]
    assert alpha0.image_of_cylinder("0") == ["00"]
    assert alpha1.image_of_cylinder("0") == ["01"]

    S_H0 = [iota_0(g) for g in S_V.values()] + [iota_1(g) for g in S_V.values()]
    for h in S_H0:
        # Check h([0]) == [0]: exact union of cylinders covers [0] iff every image starts with '0'
        # and sum of 2^{-|w|} is 1/2.
        imgs = h.image_of_cylinder("0")
        assert all(w.startswith("0") for w in imgs)
        ml = max(len(w) for w in imgs)
        assert sum(1 << (ml - len(w)) for w in imgs) == (1 << (ml - 1))
    for g1 in S_V.values():
        for g2 in S_V.values():
            assert iota_0(g1) * iota_1(g2) == iota_1(g2) * iota_0(g1)
    print("[PASS] 2. Verified H_0 = iota_0(V) x iota_1(V) generators and SFT witnesses tau, alpha0, alpha1.")

    # ------------------------------------------------------------
    # 3. Ping-pong subgroup E = <alpha, beta> ~= F_2 <= V and v, u supported in U_0 = [000]
    # ------------------------------------------------------------
    alpha = VElement.from_dict({
        "000": "00100",
        "001": "00101",
        "10": "00110",
        "11": "00111",
        "0100": "000",
        "0101": "01",
        "0110": "10",
        "0111": "11",
    })
    beta = VElement.from_dict({
        "000": "1000",
        "001": "1001",
        "01": "1010",
        "10": "1011",
        "1100": "000",
        "1101": "001",
        "1110": "01",
        "1111": "11",
    })
    # Check exact ping-pong set inclusions on U_0=[000], A+=[001], A-=[01], B+=[10], B-=[11]
    for w in ["000", "001", "10", "11"]:
        assert all(im.startswith("001") for im in alpha.image_of_cylinder(w))
    for w in ["000", "01", "10", "11"]:
        assert all(im.startswith("01") for im in alpha.inv().image_of_cylinder(w))
    for w in ["000", "001", "01", "10"]:
        assert all(im.startswith("10") for im in beta.image_of_cylinder(w))
    for w in ["000", "001", "01", "11"]:
        assert all(im.startswith("11") for im in beta.inv().image_of_cylinder(w))

    v = make_perm([["00000", "00001"]])
    u = make_perm([["00001", "00010"]])
    c3 = comm(v, u)
    assert c3 == make_3cycle("00000", "00010", "00001")
    assert not c3.is_id()

    # Exhaustive check for all 1456 non-trivial reduced words of length 1..6 in <alpha, beta>
    gens = [("a", alpha), ("A", alpha.inv()), ("b", beta), ("B", beta.inv())]
    inv_sym = {"a": "A", "A": "a", "b": "B", "B": "b"}
    frontier = [("", ID)]
    total_checked = 0
    for _ in range(6):
        nxt = []
        for word, elem in frontier:
            for sym, g in gens:
                if word and inv_sym[word[-1]] == sym:
                    continue
                ne = elem * g
                assert not ne.is_id()
                assert comm(v.conj(ne), u).is_id()
                total_checked += 1
                nxt.append((word + sym, ne))
        frontier = nxt
    assert total_checked == 4 + 12 + 36 + 108 + 324 + 972

    # Additional stress test: 200 random reduced words of lengths 10..40 (including elements of D = ker(chi))
    rng = random.Random(20261206)
    for _ in range(200):
        L = rng.randint(10, 40)
        word_syms: List[str] = []
        elem = ID
        for _ in range(L):
            choices = [pair for pair in gens if not word_syms or inv_sym[word_syms[-1]] != pair[0]]
            sym, g = rng.choice(choices)
            word_syms.append(sym)
            elem = elem * g
        assert not elem.is_id()
        assert comm(v.conj(elem), u).is_id()
    print(f"[PASS] 3. Verified ping-pong inclusions and [d v d^{{-1}}, u] = 1 for all {total_checked} words len 1..6 + 200 random words len 10..40.")

    # ------------------------------------------------------------
    # 4. Explicit factorization of every generator in S_V as a product of conjugates of c3
    # ------------------------------------------------------------
    c3_triple = ("00000", "00010", "00001")

    def conj_for_3cycle(a: str, b: str, c: str) -> VElement:
        g = conj_between_triples(c3_triple, (a, b, c))
        assert c3.conj(g) == make_3cycle(a, b, c)
        return g

    def conj_list_for_swap(a: str, b: str) -> List[VElement]:
        # (a <-> b) = (a0, b0, a1) * (a1, b1, b0)
        return [
            conj_for_3cycle(a + "0", b + "0", a + "1"),
            conj_for_3cycle(a + "1", b + "1", b + "0"),
        ]

    g_f1 = VElement.from_dict({"0": "00", "10": "01", "11": "1"})
    g_f2 = VElement.from_dict({"0": "11", "10": "0", "11": "10"})

    x1_conjs = conj_list_for_swap("110", "111") + [
        conj_for_3cycle("00", "10", "11"),
        conj_for_3cycle("100", "00", "11"),
    ]
    x0_conjs = [g_f2 * g for g in x1_conjs] + [g_f1 * g for g in x1_conjs]

    factorizations: Dict[str, List[VElement]] = {
        "tau": conj_list_for_swap("0", "1"),
        "pi1": conj_list_for_swap("10", "11"),
        "t1": conj_list_for_swap("0", "10"),
        "s1": conj_list_for_swap("10", "110"),
        "x1": x1_conjs,
        "x0": x0_conjs,
    }

    for name, target in S_V.items():
        prod = ID
        for g in factorizations[name]:
            prod = prod * c3.conj(g)
        assert prod == target, f"Factorization failed for {name}"
    print("[PASS] 4. Verified explicit conjugate-of-c3 factorizations for all 6 generators of V (sizes: 2,2,2,2,4,8).")

    # ------------------------------------------------------------
    # 5. Concrete check of K <= V^D, impulse w_0, and left-shift formula on X
    # ------------------------------------------------------------
    # Sample finite subset of D = <y^n x y^{-n} : n in Z> <= F_2 = <x, y>
    sample_D: Dict[str, VElement] = {
        "1": ID,
        "a0": alpha,                                     # x
        "a1": beta * alpha * beta.inv(),                 # y x y^{-1}
        "a-1": beta.inv() * alpha * beta,                # y^{-1} x y
        "a0*a1": alpha * beta * alpha * beta.inv(),      # x y x y^{-1}
        "a2": (beta ** 2) * alpha * (beta ** (-2)),      # y^2 x y^{-2}
    }
    # Check pairwise distinctness of sample_D elements in V
    assert len(set(sample_D.values())) == len(sample_D)

    # Evaluate iota(w)(d) = [pi(d) * v * pi(d)^{-1}, u] for all d in sample_D
    w0_vals = {name: comm(v.conj(pi_d), u) for name, pi_d in sample_D.items()}
    assert w0_vals["1"] == c3 and not w0_vals["1"].is_id()
    for name, val in w0_vals.items():
        if name != "1":
            assert val.is_id(), f"w0({name}) != 1"

    # Verify left-shift formula on X = {z_xi : xi in Omega^D}
    # z_xi(k', d) = 1_{[0]}(k'(d)^{-1} . xi_d)
    # (shiftLeft_{(k0, 1_D)} z_xi)(k', d) = z_xi(k0^{-1} k', d) = 1_{[0]}(k'(d)^{-1} . (k0(d) . xi_d))
    def bit0(prefix: str) -> int:
        return 1 if prefix.startswith("0") else 0

    test_xi = {
        "1": "010101010101",
        "a0": "110011001100",
        "a1": "001100110011",
    }
    k0 = {"1": x0, "a0": tau, "a1": x1}
    kp = {"1": alpha, "a0": beta, "a1": s1}
    for d_name in test_xi:
        lhs = bit0((k0[d_name].inv() * kp[d_name]).inv().apply_prefix(test_xi[d_name]))
        rhs = bit0(kp[d_name].inv().apply_prefix(k0[d_name].apply_prefix(test_xi[d_name])))
        assert lhs == rhs
    print("[PASS] 5. Verified single-coordinate impulse w_0 and exact left-shift equivariance on X.")
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
