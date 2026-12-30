# V3 · Exact values through four deletions

For a prime $p$, let $N=p^2+p+1$. Write $z(m,n)$ for the largest number of ones in an $m\times n$ Boolean matrix with no all-one $2\times2$ submatrix.

| New exact value | Lean theorem |
| --- | --- |
| $z(N-3,N-3)=(p+1)(N-3)-(3p-3)$ | [Triple truncation](ZarankiewiczK22.lean#L2742) |
| $z(N-4,N-4)=(p+1)(N-4)-(4p-5)$ | [Quadruple truncation](ZarankiewiczK22.lean#L2750) |
| $z(N-2,N-1)=(p+1)(N-2)-(p-1)$ | [Mixed truncation](ZarankiewiczK22.lean#L2222) |
| $z(m,N-1)=pm+p^2$ for $p^2\le m\le p^2+p$ | [Mixed family](ZarankiewiczK22.lean#L2214) |

[`zarankiewicz_k22_prime_small_deletions_exact`](ZarankiewiczK22.lean#L2759) combines the new squares with [V2](NEXT_STEP_RESULT_V2.md) and the [earlier results](NEXT_STEP_RESULT.md). For every $0\le d\le4$,

$$
\boxed{z(N-d,N-d)=(p+1)(N-d)-\bigl(d(p+1)-\max\{d,3d-3\}\bigr).}
$$

Each exact theorem pairs a witness with an upper bound over **all** rectangle-free matrices of those dimensions. The bounds for three and four deletions hold at every integer order $q\ge2$. The witnesses use the prime-order construction `pg2Inc`. A general construction of $\mathrm{PG}(2,p^k)$ for $k>1$ remains open in this file.

## Checked values

| $p$ | $N$ | Three deletions | Four deletions | Mixed rectangle |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 7 | $z(4,4)=9$ | $z(3,3)=6$ | $z(5,6)=14$ |
| 3 | 13 | $z(10,10)=34$ | $z(9,9)=29$ | $z(11,12)=42$ |
| 5 | 31 | $z(28,28)=156$ | $z(27,27)=147$ | $z(29,30)=170$ |
| 7 | 57 | $z(54,54)=414$ | $z(53,53)=401$ | $z(55,56)=434$ |

At side 10 both KST tests allow 35 ones because $35(35-10)=875\le900$. The discrete bound at 3 also allows 35, with equality $6\cdot35+10=10^2+10\cdot3\cdot4$. Counting the intersections of five selected rows with all rows excludes 35.

## A bound for rectangles

Let $e$ be the number of ones in an $m\times n$ matrix. If $k\le m$ and $e\ge qm+k$, [the selection lemma](ZarankiewiczK22.lean#L2033) gives $k$ rows containing at least $(q+1)k$ ones. Take $k$ rows of degree at least $q+1$ if possible. Otherwise keep all such rows and fill the remaining places. Each discarded row then costs at most $q$ ones.

Write $B$ for the selected total and $b_j$ for the number of selected ones in column $j$. Counting ordered pairs of selected rows gives $\sum_j b_j^2+k\le k^2+B$. Since $(b_j-t)(b_j-t-1)\ge0$ for integers, [summing the inequality](ZarankiewiczK22.lean#L2040) gives

$$
2tB+k\le k^2+nt(t+1).
$$

[`k22_near_square_bound`](ZarankiewiczK22.lean#L2069) applies this with $n=q^2+t$. For nonnegative integers satisfying

$$
q^2+t^2+t\le 2qt+q+2b,\qquad b(b+1)<2t,\qquad m\ge qt+b,
$$

it yields $e\le qm+qt+b$. In fact, at $k=qt+a$ the right side of the selected-row bound minus $2t(q+1)k+k$ is at most $a(a-1)+2t(b-a)$. For $m>qt+b$ choose $a=b+1$. The difference is negative, ruling out a total of $qm+qt+b+1$. At $m=qt+b$ use the whole matrix and $a=b$. One extra incidence costs $2t$, exceeding the available $b(b-1)$.

- **One point removed.** Set $t=q$ and $b=0$. For $q=p$ prime and $p^2\le m\le p^2+p$, [keep the first $m$ lines](ZarankiewiczK22.lean#L2179) of `pg2Trunc p`. The $p^2$ nonvertical lines have degree $p+1$ and the remaining $m-p^2$ lines have degree $p$. This gives exactly $pm+p^2$.
- **Three deletions.** For $q\ge4$, set $t=q-2$, $b=1$ and $m=n=q^2+q-2$. This gives $e\le(q+1)n-(3q-3)$. At $q=2$ the full discrete bound suffices. At $q=3$, 35 ones would give five rows containing at least 20. The selected-row bound at $t=1$ forces $B=20$, with every $b_j\in\{1,2\}$, hence every $b_j=2$. Writing $D_j$ for the full column degree, counting the selected rows against all ten rows gives $\sum b_jD_j+5\le50+20$. But $2e+5\ge75$. [Lean combines the two counts directly](ZarankiewiczK22.lean#L2103).

**A consequence for larger deletion counts.** In the same rectangle bound take $1\le d\le q$, $t=q+1-d$, $b=(d-1)(d-2)/2$ and $m=n=q^2+t$. The first hypothesis is an equality. If $b(b+1)<2t$, then $b\le t$ and $qt+b\le n$, giving

$$
z(n,n)\le (q+1)n-d(q+1)+\frac{d(d+1)}2.
$$

This is an algebraic consequence of the general Lean bound. For $d=4$ the strict gap condition requires $q\ge10$. In that range the formula leaves room for one extra incidence, which the next argument excludes.

## Why four deletions work

In [Section 12](ZarankiewiczK22.lean#L2232), put $n=q^2+q-3$, $t=q-3$ and $k=q^2-3q+3$. For $q\ge4$, suppose there are at least $qn+k$ ones, one more than claimed. Transpose if necessary so that the column excess $F=\sum_j\max(0,D_j-q-1)$ is at most the corresponding row excess. Put $u=\min(F,2)$.

1. **Improve the selected total.** If $F>0$, a column of degree $D\ge q+2$ forces at least two units of row shortfall below $q$. Its incident rows meet at most $n-1$ other columns in total, whereas $(q-1)D\ge n+1$. With at least $u$ units of both row excess and row shortfall, [the stronger selection lemma](ZarankiewiczK22.lean#L2003) gives $B\ge(q+1)k+u$. It retains excess among the high rows or discards shortfall among the low rows.
2. **Use both pair counts.** The selected-row bound leaves $2tu\le6$. To count selected rows against all rows, bound each column's contribution by
   $$
   b_j(q+1-D_j)\le (t+1)\max(0,q+1-D_j)+(b_j-t)(b_j-t-1).
   $$
   For a column below target with $b_j>t+1$, only $(b_j,D_j)=(t+2,t+2),(t+2,t+3),(t+3,t+3)$ need checking. Summing, using $\sum b_jD_j+k\le kn+B$ and the internal pair bound, [gives](ZarankiewiczK22.lean#L2402)
   $$
   2q+(q+2t)u\le6+(t+1)F.
   $$
3. **Exclude all excesses.** The last inequality fails for $F=0$ and $F=1$. If $F\ge2$, then $u=2$ forces $t=1$, so $q=4$. At side 17 the discrete degree bound leaves at most 12 units of slack at 75 ones. Each unit of excess costs at least two, so $F\le6$. It follows that the last inequality would require $20\le18$.

At $q=2$ the full discrete bound suffices. At $q=3$, 30 ones at side 9 would force every column degree into $\{3,4\}$. Select three rows with at least 12 ones. For each column $9b_j+2D_j\le2b_jD_j+8+b_j^2$. Summing and using both pair counts gives $6B+2e+9\le135$, contradicting $B\ge12$ and $e\ge30$.

## Matching constructions and a larger lower-bound family

[`pg2PencilTrunc_witness`](ZarankiewiczK22.lean#L2700) works throughout $2\le d\le p+2$. Delete $d-1$ lines through the origin, the line at infinity, the origin and the $d-1$ corresponding points at infinity. The deleted lines and points share $3d-3$ incidences. The surviving matrix has

$$
(p+1)(N-d)-\bigl(d(p+1)-(3d-3)\bigr)
$$

ones. In Lean the first truncation removes the line at infinity and the vertical direction. Removing $x=0$ and the origin costs another $2p$ ones. The remaining lines $y=ix$ and their corresponding direction points form an induced matching with every endpoint of degree $p$. Deleting the first $d-2$ matched pairs costs $(d-2)(2p-1)$ ones. Each restriction preserves rectangle-freeness.

The cases $d=3,4$ give six and nine shared incidences respectively. For $4<d\le p+2$ this construction gives a lower bound only. For example, the witness theorem gives 120 ones at side 24 when $p=5,d=7$.

## V3 verification record (historical)

The direct check ran with Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, on arm64 macOS, with `autoImplicit=false` and warnings treated as errors. It returned zero diagnostics.

**106 of 106 theorem declarations passed the axiom audit.** The 73 V2 proofs are unchanged. V3 adds 15 public theorems and 18 private lemmas. The source has zero imports, no proof holes, no native decision tactic and no added axioms.

| Dependencies from `#print axioms` | All theorems | V3 additions | Definitions |
| --- | ---: | ---: | ---: |
| `propext`, `Classical.choice`, `Quot.sound` | 93 | 32 | 0 |
| `propext` alone | 9 | 1 | 0 |
| None | 4 | 0 | 15 |

The strict standard-input run passed 44 exact-value checks. It covered the five deletion counts and every row count in the mixed family at each of 2, 3, 5 and 7, plus three direct applications of the named theorems. It also checked the side-24 construction, the side-17 upper bound at composite order 4 and both side-10 comparisons.

Verification stayed local. The temporary Lean fragments occupied 60 KiB together before cleanup, well within the 50 MB limit. No external push was made.

V3 source SHA-256 was `00ce0e08d136ea2616ad435489a54b77eac1b18cf021815fc5907172e2513e13`.

### Reproduce against the current source

The V3 checks include 20 squares, 21 mixed rectangles, three direct applications, the side-24 witness, the side-17 upper bound and the two comparisons at side 10. The [Lean checks](ci/Checks.lean) run with the complete [declaration audit](ci/verify.py) from the repository root.

```sh
python3 -I -B ci/verify.py
```
