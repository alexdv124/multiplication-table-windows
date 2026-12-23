# Distinct products between consecutive squares in the multiplication table

[Theorem in Lean](Window/Statement.lean#L8) · [Verify the proof](#verify-the-proof) · [Proof guide](#proof-guide) · [Related work](#related-work)

How many **distinct values** of the $N\times N$ multiplication table lie in $(k^2,(k+1)^2]$? This repository gives a Lean 4 proof of two-sided bounds for every integer pair $1\le k<N$. The same constants work throughout the table, including the last window.

## Theorem

Let $R(N,k)$ count the integers $m$ in $(k^2,(k+1)^2]$ that can be written as $m=ab$ with integers $1\le a,b\le N$. Each value counts once, regardless of how many cells contain it.

Let $H(x,y,z)$ count the positive integers up to $x$ with at least one positive divisor $d$ satisfying $y<d\le z$. This includes the divisor $1$ when $y<1\le z$.

The theorem [`multiplication_window`](Window/Statement.lean) establishes the uniform comparison

$$
\boxed{\displaystyle
\frac{R(N,k)}{2k+1}
\asymp
\frac{H(2k^2,k^2/N,k)}{2k^2}
}
$$

The left side measures the fraction of the $2k+1$ integers in the window that appear in the table. The right side measures the frequency of a divisor in the specified range over a longer interval. There exists a single $C>0$ such that the left side lies between $1/C$ and $C$ times the right side for every $1\le k<N$. The bounds give an order of magnitude and leave the limiting ratio open.

### Example

For $N=10$ and $k=5$, six of the eleven integers in $(25,36]$ appear in the table.

$$
27,\quad 28,\quad 30,\quad 32,\quad 35,\quad 36.
$$

The products $3\cdot10$ and $5\cdot6$ both contribute the same value, 30. The upper square $36=6\cdot6$ is included. The eligible divisors are 3, 4 and 5. Exactly 29 integers from 1 through 50 have at least one of them, so the two densities in the theorem are $6/11$ and $29/50$.

The value $33=3\cdot11$ illustrates a subtlety. It passes the divisor test, but its cofactor exceeds 10 and no other factorization puts it in the table.

## Verify the proof

Install Git and [elan](https://github.com/leanprover/elan). On Linux, macOS or WSL, run

~~~sh
git clone https://github.com/alexdv124/multiplication-table-windows.git
cd multiplication-table-windows
sh verify.sh
~~~

The project pins [Lean 4.36.0-rc2](lean-toolchain) and [mathlib](lakefile.toml) with a [dependency lockfile](lake-manifest.json). The first run needs internet access and space for the dependencies. The [verification script](verify.sh) fetches the mathlib cache for the imported modules, builds the proof, runs the axiom audit and replays all 37 proof modules in the Lean kernel.

Look for the following line in the output of [Audit.lean](Audit.lean).

~~~text
'multiplication_window' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The script also checks the axiom reports for `Window.middle_input` and `Window.all_windows`. It exits with status zero and prints `Verified multiplication_window.` after successful replay. [Replay.lean](Replay.lean) uses the same Lean kernel for the second pass.

<details>
<summary>Run each step separately</summary>

From the repository root, run these commands in a POSIX shell.

~~~sh
lean --version
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' Window/*.lean Window/Middle/*.lean | sort -u)
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env sh replay.sh
~~~

[Audit.lean](Audit.lean) prints the main statements and the axiom dependencies of 160 public theorems. To repeat verification with the dependencies already built, run `SKIP_CACHE=1 sh verify.sh`.

</details>

## Proof guide

1. **Reduce table membership to a divisor count.** Set aside the upper square. Let $D$ count the integers in $(k^2,k^2+2k]$ with a divisor in $(k^2/N,k]$. Every extra value admitted by this test is a multiple of $\lfloor k^2/N\rfloor+1$. [Compare.lean](Window/Compare.lean) proves $D\le 3R$ and $R\le 2D$.
2. **Handle the outer ranges.** [Near.lean](Window/Near.lean) and [Wide.lean](Window/Wide.lean) control the two outer ranges. In particular, [Edge.lean](Window/Edge.lean) proves the exact formula $R(N,k)=2(N-k)$ whenever $(N-k)^2<N$. The last window contains just $N(N-1)$ and $N^2$.
3. **Compare the intervals in the middle range.** A [fractional-part bound](Window/Middle/Discrepancy.lean) and an [induction over primes](Window/Middle/Recursion.lean) yield a [common density parameter](Window/Middle/Transfer.lean) for the short and long intervals. [Transfer.lean](Window/Transfer.lean) controls the multiplicity of representations.
4. **Combine the estimates.** [Uniform.lean](Window/Uniform.lean) states the required intermediate estimate as `MiddleInput`. [Proof.lean](Window/Middle/Proof.lean) proves it and derives `Window.all_windows`. [Statement.lean](Window/Statement.lean) spells out both finite sets and all quantifiers directly in the final theorem.

## Related work

For fixed $0<a<b<1$, [Kevin Ford's Corollary 2](https://arxiv.org/pdf/math/0401223#page=6) and the theorem above imply, uniformly for $aN\le k\le bN$ as $N$ grows,

$$
\frac{R(N,k)}{2k+1}
\asymp_{a,b}
\frac{1}{(\log N)^\delta(\log\log N)^{3/2}},
\qquad
\delta=1-\frac{1+\log\log 2}{\log 2}.
$$

Indeed, the divisor range $(k^2/N,k]$ contains $(bk,k]$ and is contained in $(ak,k]$. Ford's global estimate applies to both fixed ratios. This deduction uses an external theorem and lies outside the Lean formalization.

[M. M. Ross](https://michaelmross.github.io/multiplication-table/) studies the distribution of products near perfect squares computationally. The comparison here leaves questions about concentration and variance open. We welcome references clarifying the relationship with the [restricted multiplication table problem](https://sites.google.com/view/shman/number-theory-seminar-2026-27) discussed by Stelios Sachpazis in joint work with Dimitris Koukoulopoulos and Yuetong Zhao. We make no claim of priority.

## AI assistance and review

The project owner directed the investigation. OpenAI Codex developed the argument and wrote the Lean formalization. AI agents assisted with checking the reasoning and searching for prior work. The proof can be checked locally using the commands above. External mathematical review is welcome.

## Source history

This edition preserves the history of the [original public project](https://github.com/tkuzyuminskaya1988-hue/multiplication-table-windows). The Lean sources are unchanged. The [verification workflow](.github/workflows/verify.yml) is available on demand in GitHub Actions.
