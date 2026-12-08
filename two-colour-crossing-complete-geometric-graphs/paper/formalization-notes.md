# Manuscript and formalization versions

Updated: 26 October 2026 after parameter cleanup. This note concerns the newly authored [manuscript source](tex/main.tex), its [PDF](manuscript.pdf), and the final Lean theorem described in the [formalization scope](../docs/formalization.md).

## Constants used in the new manuscript

| Item | Earlier reference draft | Current manuscript and final formalization |
| --- | --- | --- |
| Local crossing contribution | At most `2 S W^4 / 3` | The conservative bound `2 S W^4`, with a complete counting proof. The sharper earlier bound is not claimed to have been formalized. |
| Aggregate error window | `E_minus + E_plus < Delta / 2^19` | `4 * (E_minus + E_plus) < Delta`. The larger permitted window supports smaller construction parameters and the same quarter-signal threshold. |
| Selected-edge unary budget | `10 B S W^2` | The actual selected-edge total is at most `8 S H^13`, hence at most the stated budget `10 B S W^2 = 10 S H^13`. |
| Canonical phase | Strict `u + v < 1` | The same strict convention, including midpoint ties. |
| Geometric scales | Successive small-parameter choices | The explicit Lean scales `mu = eta^2 / (10000 (W+1))` and `tau = mu eta^2 / (1000 (B+1))`, with quantitative sign margins and fixed rational insertion grids. |
| Encoding and threshold | Informal polynomial construction | A deterministic algorithm and explicit bit arguments accompany Lean's legal rational instance and two-way integer-threshold equivalence. |

Here `eta` is the minimum of one and all nonzero distances between the early/late macro parameters and dummy parameters; it does not include frame spacing. The new manuscript also uses the formal construction's dummy parameters `-1/4 + v/(2(D_m+1))`. All program multiplicities are chosen after their prototype tables and responses are fixed.

The scale choice is `q = 16 (n+1)`, `S = nq`, `d = S+1`, `H = 2^4200 d^14`, `W = H^4`, `B = H^5`, and `o = 514 S W`. The point count is bounded by a fixed polynomial of degree 140 in the source size. The source envelope is `F(n) = 2^4270 (n+1)^28`, with point budget `3F(n)^5` and coordinate-bit budget `2^17 F(n)^10` (degrees 140 and 280). The previous public choices were `q = 2^20 (n+1)`, `H = 2^20000 d^40`, and degrees 400 and 800. The constants remain enormous; no practical full-size target instance was generated or optimized.

An earlier reference draft informed the research. The public source is a separate, newly authored manuscript; the earlier status paragraphs and diagnostic counts are not inherited as current claims. The current public source and PDF are identified by the release manifest.

## Formalization boundary

`Q4.Candidate.ConstructedReduction.constructed_maxcut_instance` relates represented permutation-graph MaxCut to a **single** fixed straight-line drawing of a complete unweighted graph. All target edges remain free to take either colour. The same rational coordinates satisfy injectivity, general position, encoding bounds, and the two-way threshold equivalence.

The theorem explicitly takes the known convex complete-graph optimum formula as a mathematical parameter. That literature result and the source NP-hardness theorem were not reproved in Lean. The project does not define machine complexity classes or prove a machine-time bound in Lean. The complete complexity conclusion combines the formalized new mathematics, the cited external theorems, and the written effective-construction proof, including NP membership, common-denominator integer coordinates and the separate threshold bit bound. See the [theorem statement](../docs/theorem.md), [proof guide](../docs/proof-guide.md), and [effective reduction](../docs/effective-reduction.md).

The public verification checked 128 source files: 127 dependency modules and one explicit aggregate entry point. Eight modules were revised for the smaller parameters; the other 119 retain their original bytes. Current and historical source hashes are recorded separately. Its designated axiom queries have dependencies only on `propext`, `Classical.choice`, and `Quot.sound`. The earlier full-workspace check covered 173 files; that historical count must not be confused with the public package. Both checks reused pinned external dependency caches and did not rebuild all of mathlib. Exact commands, counts and trust boundaries are in the [verification record](../verification/audit/README.md).

## Audit corrections

The [audit overview](../verification/audit/README.md) distinguishes mathematical proof, finite Python diagnostics, Lean verification, and LLM-assisted review. Incorrect claims in an earlier third-party aggregate report were not carried into the new manuscript: these included `Theta(n^42)`, substituted scale formulas, `min(B,o)=B`, a uniform `floor(-gamma/B)` rank correction, and `y_R-a_s<0`. The actual rank correction uses gap-dependent weights and a cumulative greedy construction; the actual geometry has `a_s < y_L < y_R < b_t`.

LLM-assisted reviews are not human journal peer review. Neither review outcomes nor finite diagnostics establish a numerical correctness probability or journal acceptance. The public preprint is attributed to **Myyura**, **The Kai Project**, and licensed **CC BY 4.0**, as instructed by the author.


## Material moved out of the manuscript on 26 October 2026

The former manuscript section on verification has been removed from the article. Its complete pre-revision text is retained below for provenance; the current scope and commands are maintained in `../docs/formalization.md` and `../lean/README.md`. In this retained text, section references, constants, error windows and size bounds refer to the 22 October version; they are historical, not current parameter claims.

```latex
\section{Formal verification and reproducible computations}\label{sec:formalization}

The Lean development proves the construction and threshold equivalence
used in Theorem~\ref{thm:main}. Its principal declaration is
\begin{center}
\texttt{Q4.Candidate.ConstructedReduction.}\\
\texttt{constructed\_maxcut\_instance}.
\end{center}
For every $n\geq1$, permutation $\pi$ and integer source threshold $k$,
it produces one point count $N$, one coordinate function
$\mathrm{coords}:\mathrm{Fin}(N)\to\Q^2$, and one integer threshold
$\kappa$. The same witness satisfies injectivity, general position,
coordinate encoding bounds and the equivalence
\[
 \exists\chi\;M(\mathrm{coords},\chi)\leq\kappa
 \quad\Longleftrightarrow\quad
 \exists\text{ a cut of the inversion graph of }\pi\text{ of size at least }k.
\]
The colours on the left range over every edge of $K_N$ freely.
The formal construction gives, with
$\widehat H=2^{20840}(n+1)^{80}$,
\[
 N\leq3\widehat H^5,
 \qquad L_{\mathrm{coord}}\leq2^{17}\widehat H^{10},
\]
where each coordinate has an integer numerator and nonzero denominator
of absolute value at most $2^{L_{\mathrm{coord}}}$.

\subsection{Scope and external assumptions}

The final Lean declaration has the explicit mathematical hypothesis
\begin{center}
\texttt{forall m, ConvexOptimum m (knownZ m)}.
\end{center}
Here \texttt{ConvexOptimum} asserts both a lower bound for every free
two-colouring of the chords and existence of an attaining colouring;
\texttt{knownZ} is the value $Z$ above. This hypothesis is supplied in the
mathematical proof by the established two-page theorem
\cite{Abrego2013}. Its conversion to the actual frame and dummy chord
objectives is formalized. The literature theorem itself is not reproved
in this development and is not introduced as a custom Lean axiom.

The formal proof constructs the program points and their multiplicities,
proves general position, and establishes palette forcing within the core
optimization. It includes the selected-edge costs, source amplification,
partition of the complete edge set, computable background and strict
error gap. The source optimum and background optimum are not inputs to
the construction.

A guide in the repository maps these parts of the proof to their Lean
modules. The final declaration depends on 123 construction modules and
four shared foundation modules; a separate aggregate file imports them
for verification.

The development uses the conservative local bound $2SW^4$ and proves
$2^{18}(E_-+E_+)<\Delta$. These are the bounds used in the final
reduction here.

The source NP-hardness theorem \cite{Figueiredo2023}, complexity classes,
machine running times, membership in NP, and the separate output-threshold
bit bound are not formalized in Lean. Their mathematical proofs and
references are given in this paper and in the effective-reduction notes.
In particular, a small-coordinate existence theorem alone would not
prove the required polynomial construction time; the explicit finite
selection algorithm supplies this additional fact.

\subsection{Verification procedure}

The public source contains the dependency closure just described.
The Lean version is fixed to 4.34.1 and the mathlib dependency and its
transitive revisions are fixed by the Lake manifest.

The verification script first compares the source set with this closure
and its SHA256 manifest. It checks for proof placeholders and custom
axioms, builds the aggregate entry point, elaborates every source file
individually, and checks the outputs of the retained explicit
\texttt{\#print axioms} commands, including the final theorem. It also
checks that source and configuration hashes did not change during the
run. The permitted kernel axiom dependencies are
\texttt{propext}, \texttt{Classical.choice}, and \texttt{Quot.sound}.
The axiom queries cover the designated key declarations, including the
final theorem; they do not enumerate every declaration in mathlib.
The trust boundary includes Lean, the pinned dependencies and their
compiled artifacts, and the ordinary compiler and hardware stack.

\subsection{Finite checks and use of AI}

Four standard-library Python programs provide exact finite diagnostics:
the six-point completion obstruction in Appendix~\ref{app:completion};
core combinatorics for all six orders of three source vertices; two
reduced geometric realizations with actual general-position insertion
and crossing-table checks; and rational or integer checks of selected
parameter inequalities. The programs use exact arithmetic. Their
recorded inputs and expected outputs are distributed with the source.
They do not generate or solve the extremely large target instances of
the reduction and are not used as proofs of statements for unbounded
input sizes.

AI systems assisted the exploration, formalization and writing of this
paper. Separate LLM-assisted reviews examined the definitions and the
reduction, including its effective coordinate construction. These
reviews are distinct from the Lean checks and do not constitute human
peer review. The repository documents their scope and the verification
commands.
```
