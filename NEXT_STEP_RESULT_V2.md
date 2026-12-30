# Two deletions from a projective plane

**For every prime $p$, write $N=p^2+p+1$.** The next square value is

$$
\boxed{z(N-2,N-2;2,2)=(p+1)(N-2)-(2p-1).}
$$

The proof also gives an **asymmetric family**. For natural $m,s$ with $m+s=N$ and $s(s-1)<2p$,

$$
\boxed{z(m,N;2,2)=(p+1)m.}
$$

Taking $s=1$ gives $z(p^2+p,p^2+p+1;2,2)=(p+1)(p^2+p)$. The condition also allows $s=2$ for every prime and $s=3$ for every prime at least 5.

Each exact theorem proves existence of a rectangle-free Boolean matrix with the stated number of ones and a matching upper bound for **every** rectangle-free matrix of those dimensions. The projective-plane constructions use the existing `IsPrimeNat` hypothesis. The upper bounds do not require primality. The advance here is relative to the [previous local proof](NEXT_STEP_RESULT.md). Prime-power constructions for general $p^k$ with $k>1$ remain outside these results.

## Checked values

| Prime | Dimensions | Exact number of ones | Construction |
| ---: | ---: | ---: | --- |
| 2 | 5 × 5 | 12 | Two lines and two points deleted |
| 3 | 11 × 11 | 39 | Two lines and two points deleted |
| 5 | 29 × 29 | 165 | Two lines and two points deleted |
| 3 | 12 × 13 | 48 | One line deleted |
| 5 | 28 × 31 | 168 | Three lines deleted |

**Why the new square bound matters.** At side 11, the two KST tests both allow 40 ones since $40(40-11)=1160\le 1210=11^2(11-1)$. Even the discrete column bound at $q=3$ allows 40 since $6\cdot40+11=251\le253=11^2+11\cdot3\cdot4$. The new proof rules out 40 and constructs 39.

## Square proof

[Section 8](ZarankiewiczK22.lean#L1526) establishes the [upper bound](ZarankiewiczK22.lean#L1838) for every natural $q\ge2$. Write $n=q^2+q-1$, $r=q+1$, $t=q-1$. Suppose the matrix has $e\ge rn-2q+2$ ones. Define $E$ as the sum of $\max(0,d-r)$ over row degrees $d$, and $F$ analogously over columns.

1. **Bound the excess.** For a set of $k$ rows with at least $rk+X$ ones, let $b$ count its entries in a column of total degree $d$. Apply $(2a+1)x\le x^2+a(a+1)$ to $x=d+b$ for $a=q+1,q+2$. Bound the sums of $d^2,b^2,bd$ by counting intersections. Two distinct rows meet in at most one column. The resulting inequalities are

   $$
   2qX+5k+2+2q\le 2q^2+k^2,\qquad
   2(q+1)X+(2q+7)k+8\le 4q^2+4q+k^2.
   $$

   The second excludes $X\ge2q$ when $k\le2q$. Taking up to $2q$ rows strictly above target proves $E<2q$. Taking all strictly above target gives both inequalities with $X=E$ and $k\le E$. Counting intersections of a single column with all columns now bounds each column excess $f$ by 3.

2. **Count intersections twice.** Select all $h$ rows of degree at least $r$. They contain $rh+E$ ones, and $n-h\le 2q-2+E$. For each column $j$, let $b_j$ count its ones in these rows, let $f_j$ be its excess, and put $P=\sum_j b_j f_j$. Counting intersections of the selected rows with all rows gives

   $$
   qE+P+2\le qF+2E.
   $$

   Counting intersections just within the selected rows gives $\sum_j b_j^2+h\le h^2+rh+E$. Using the bound on $n-h$ gives $\sum_j (b_j-t)(b_j-q)\le E(E-1)$. These terms are nonnegative because $t,q$ are consecutive integers. For $0\le f\le3$, the pointwise inequality $tqf\le 2tbf+3(b-t)(b-q)$ therefore gives

   $$
   tqF+3E\le 2tP+3E^2.
   $$

3. **Transpose to contradict strict growth.** The integer estimates in step 1 imply $3E^2+4tE<3E+tqE+4t$. For $q\ge10$ this follows from $E<2q$ alone. For $2\le q\le9$, `double_numeric` uses Lean's kernel-reduced `decide` on the implication from both inequalities in step 1 to this estimate, with $0\le E<2q$ and $0\le k\le E$. Eliminating $P$ from step 2 now forces $tqE<tqF$. Applying the same argument to the transpose forces $tqF<tqE$.

4. **Attain the ceiling.** The [witness](ZarankiewiczK22.lean#L1885) starts with `pg2Trunc p`, which already deletes the line at infinity and the point for vertical lines. Delete the final vertical line and the point at infinity for slope $p-1$. These last two are nonincident and each has degree $p$ in the first truncation. Exactly $2p$ further ones disappear, giving $(p+1)(N-2)-(2p-1)$. Restricting a rectangle-free matrix preserves rectangle-freeness.

## Asymmetric proof

[Section 7](ZarankiewiczK22.lean#L1447) sums $2qd\le d(d-1)+q(q+1)$ over column degrees $d$. For an $m\times n$ matrix the ordered row-pair count gives $2qe+m\le m^2+nq(q+1)$. Substituting $n=q^2+q+1=m+s$ yields

$$
2qe\le 2q(q+1)m+s(s-1).
$$

If $s(s-1)<2q$, one more incidence would violate this bound. For prime $q$, keep the first $m$ projective lines and every point. Each surviving line still has $q+1$ points. The [general result](ZarankiewiczK22.lean#L1499) includes the [one-line case](ZarankiewiczK22.lean#L1518).

## Exact theorem statements

All three are in the `ZarankiewiczK22` namespace in [ZarankiewiczK22.lean](ZarankiewiczK22.lean#L1925).

```lean
theorem zarankiewicz_k22_prime_double_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p - 1) -> Fin (p * p + p - 1) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 1) - (2 * p - 1)) ∧
    (∀ M : Fin (p * p + p - 1) -> Fin (p * p + p - 1) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * (p * p + p - 1) - (2 * p - 1))

theorem zarankiewicz_k22_prime_line_deletions_exact (p : Nat) (hp : IsPrimeNat p)
    (m s : Nat) (hs : m + s = p * p + p + 1) (hsmall : s * (s - 1) < 2 * p) :
    (∃ M : Fin m -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * m) ∧
    (∀ M : Fin m -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * m)

theorem zarankiewicz_k22_prime_asymmetric_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p) -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p)) ∧
    (∀ M : Fin (p * p + p) -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * (p * p + p))
```

## V2 verification record (historical)

- `Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
- Source SHA-256 `31cfa77d363fd80edd83fdb323f938eb228ab24eeedd230201c9023f66a246f2`
- Both direct checks passed with zero diagnostics. The source has zero imports, zero proof holes, no native decision tactic and no new axioms.
- The strict standard-input check passed with the five exact instances and both numerical comparisons above. Every one of the 73 theorem declarations was audited with `#print axioms`. All 20 new declarations and all 20 README headlines use exactly `[propext, Classical.choice, Quot.sound]`. Across the entire file, 61 declarations use all three and 12 use a proper subset.
- Temporary Lean fragments were removed after integration. All checks ran locally. No external push or `/tmp` scratch files were needed.

### Axiom output for the 20 additions

```text
'ZarankiewiczK22.k22_discrete_column_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.asymmetric_projective_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.asymmetric_projective_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.zarankiewicz_k22_prime_line_deletions_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.zarankiewicz_k22_prime_asymmetric_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_set_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_set_numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_excess_numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_excess_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_degree_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.excess_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_square_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.column_charge_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.double_excess_increases' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.double_truncated_projective_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.sumList_fin_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.delete_last_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.pg2DoubleTrunc_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.zarankiewicz_k22_prime_double_truncated_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Reproduce against the current source

The V2 checks apply the three exact theorems to the five rows in the table and test both inequalities at side 11. The [Lean checks](ci/Checks.lean) run with the complete [declaration audit](ci/verify.py) from the repository root.

```sh
python3 -I -B ci/verify.py
```
