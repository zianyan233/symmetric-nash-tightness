# End-to-end audit of finite SJF schedules

The finite-schedule theorem in Section 1 of the paper is formalized from the entries of the payoff matrix through every permitted return of Algorithm 2. For positive targets, `guarantees_iff` proves that a schedule guarantees its LP parameter exactly when that parameter is at least its best-prefix threshold. `worst_case` proves attainment of the maximum output regret at both the published and best-prefix parameters. `infimum_targets` computes the infimum over pairs of positive integers. All Lean names below are in the `EndToEnd` namespace. [Lean source](EndToEnd.lean) · [Paper](../paper/main.tex)

## Definitions and algorithm semantics

| Paper object | Lean definition and interpretation |
|---|---|
| Finite symmetric bimatrix game | `SymmetricGame n` carries `A : Fin n → Fin n → ℝ` and `Normalized A`, the two entrywise bounds. The second payoff matrix is the transpose. Generic proofs work on a finite action type. Best responses require a nonempty action type. |
| Mixed and pure strategies | `Mixed I` is Mathlib’s real standard simplex, with a nonnegative coordinate for every action and coordinate sum one. `Simplex n` specializes this to `Fin n`, and `point i` is a pure action. |
| Payoffs and shared regret | `row A p i` is $(Ap)_i$, `col A p j` is $(p^\mathsf T A)_j$, and `pay A p q` is $p^\mathsf T A q$. `shared_column_score` checks the column player’s deviation against the transpose. `best` takes the finite maximum, `regret` subtracts self-payoff, and `isSymmetricEpsNash` bounds this regret. |
| Initial LP | `query A (i,j) l` is $A_{il}-A_{lj}$. `Saddle A x a b v` records the primal and dual pure constraints at the same value. `product_query` realizes the dual score using the product of the marginals. `saddle_exists` obtains optimal marginals from a rectangular game via `zeroSum_exists` and Mathlib’s Sion minimax theorem. `saddle_optimal` proves that the optimal column attains and minimizes `saddleGap`. |
| Schedule and targets | `Schedule` requires $K,D\ge1$. `prefixTarget D t` is $N_{t,D}/Q_{t,D}$. `Schedule.published` selects $t=K$. `Schedule.target` uses `threshold D K`, the minimum from $t=0$ through $K$, inclusive. `threshold_attained` supplies a minimizing index. |
| Near-best set and restricted LP | `B S A e t p` uses the weak inequality with window $e/(D+t)$. `OnSet` imposes support. `RestrictedValue` requires both a guaranteeing row and a bounding column. `restricted_exists` proves existence, and `restricted_test` proves that the row-exit certificate exists exactly when the value is at least $1-e$. `Feasible` tests every row in the set against the chosen column at cutoff $1-e$. |
| Prefixes and outputs | `Reach.start` requires the high saddle branch. `Reach.repair` requires $t<K$, a failed regret test, failure of the restricted row exit, and any feasible column. `next` gives the old iterate weight $(D+t)/(D+t+1)$ and the column weight $1/(D+t+1)$. `Returns` has separate constructors for the saddle exit, regret exit, restricted-row exit, and unconditional final return. `output_exists` proves existence of a return for every finite nonempty game at every nonnegative parameter. |
| Universal guarantee and counterexample | `Guarantees` quantifies over all finite nonempty normalized games and all their returns. `RationalMatrix` says every real entry is the cast of a rational. `Defeats` rules out the first exit, supplies reachable strategies at every time through $K$, and proves failure and extendibility at every reachable loop prefix. `defeats_returns` proves that every output on such a game is a last-prefix strategy with regret strictly above the parameter. |

## Theorem-by-theorem coverage

The numbering follows the shared theorem counter in the paper.

| Paper statement | Status | Lean symbols and scope |
|---|---|---|
| Theorem 1, finite schedules | Proved | `worst_case` proves an `IsGreatest` statement for the set of actual output regrets. `smallest_target` gives an `IsLeast` statement for positive guaranteed targets. `first_exit_attains` supplies a normalized rational two-action game at either parameter, and `two_unique` proves every optimal column on it equals the second pure strategy. For each real $0<e<T_{K,D}$, `finite_schedule_lower` supplies one normalized rational matrix on `Fin (S.K+3)` satisfying `Defeats`. `target_strict`, `infimum_targets`, and `limiting_guarantee` give the strict finite bound, exact infimum, and guarantees arbitrarily close above it. |
| Theorem 2, final selection | Outside the formalization | The labelled-copy construction and its simultaneous lower bound over arbitrary convex reweightings and bounded supports have no Lean theorem here. `finite_schedule_lower` covers the generated prefixes. |
| Lemma 3, regret budgets | Proved | `repair_budget` bounds regret and every column payoff from the raw support and feasibility inequalities. `WeightedHistory` records the surviving mass and list of repair masses for arbitrary weights. `iterated_budget` proves the closed form with `squareMass`. `prefix_budget` specializes to the SJF schedule. |
| Lemma 4, ideal path | Proved | `ideal_weights` gives the unnormalized distribution, `ideal_rows` computes all row scores, and `ideal_self` computes the self-payoff numerator from the matrix. `ideal_regret` gives the regret formula under the guard-best inequalities. `prefix_regrets_tendsto` proves simultaneous convergence in the finite product over all prefix indices. |
| Lemma 5, hull lower bound | Outside the formalization | The bound for arbitrary weights on the ideal hull and its uniform strict margin have no Lean theorem here. |
| Corollary 6, SJF output augmented with sparse search | Outside the formalization | `guarantees_iff` covers the SJF return. The additional search over all supports of size at most $k$ requires the labelled-copy argument. |
| Theorem 7, the Paley tournament on 331 actions | Outside the formalization | The five-set domination certificate and the exact ordinary and well-supported minima have no Lean theorem here. The pre-existing Lean file contains five-weight scalar arithmetic. |
| Proposition 8, square-subgame support contraction | Outside the formalization | `row_exit` proves the shared ordinary-regret guarantee at a restricted row exit. The support-contraction algorithm, its solve count, and its well-supported guarantee have no Lean theorem here. |

## How the uniform lower bound is proved

`guardMatrix` defines the entries of the game on the named actions. `guard_saddle` gives the initial primal and dual witnesses, and `guard_initial_unique` forces the first marginal to the pure action $a$. At a loop prefix, `stable_window` identifies the near set as precisely $G,r_t$. On that subgame, `pair_repair` rules out a row exit, supplies the pure feasible column $r_t$, and bounds the guard mass of **every** feasible column by $(1-e-h)/(\Gamma-h)$.

The formal proof chooses rational $v,d$ while keeping all ideal regret inequalities strict, fixes a rational $\Gamma>1-e$, and uses continuity in $h$ and all $K$ guard masses at $(1-e,0,\ldots,0)$. It then chooses rational $h<1-e$ close enough for the LP guard-mass bound to lie inside the resulting neighborhood. `finite_obstruction` extends the vector of guard masses one entry at a time along an arbitrary reachable history. `finite_schedule_lower` transports the resulting game and run statements to the exact numbered action set. This proof uses rational density and classical choice. It gives existence for irrational LP parameters as well as rational ones. The paper’s explicit dyadic search rule and its runtime are outside the formalization.

For the infimum, `infimum_targets` uses the schedules with $K=n\ge1$ and $D=\lfloor(1-c)n\rfloor+1$. Their published fractions converge to $c$, the best-prefix targets are bounded above by those fractions, and every finite target is strictly above $c$.

The algorithm is specified by exact real-valued LP constraints and run relations. The development proves solver existence and output correctness. It provides no executable LP implementation or polynomial-time complexity proof. The zero-target singleton variant, the labelled numerical examples, the direction experiments, and the paper’s enumeration tables are outside this verification.

## Kernel verification

The verification log records the requested command, its complete combined standard output and standard error, and exit status 0. The toolchain is Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Warnings were treated as errors. The source imports Mathlib directly. [Verification log](end_to_end_verification.log)

There are 111 explicit top-level theorem declarations and 111 matching `#print axioms` reports. Every declaration listed below has the exact result `[propext, Classical.choice, Quot.sound]` in that order. The log gives the individual kernel reports verbatim. The source contains zero proof placeholders, custom axioms, or compiler-trust primitives.

| Source section | Theorems with that exact axiom result |
|---|---|
| Mixed strategies and raw payoffs in the symmetric bimatrix game | `shared_column_score`, `avg_point`, `row_point`, `col_point`, `row_le_best`, `best_le`, `avg_le`, `le_avg`, `pay_swap`, `avg_blend`, `avg_linear`, `row_blend`, `col_blend`, `pay_blend`, `row_bounds`, `saddle_first`, `saddle_init`, `row_exit`, `repair_budget` |
| Error fractions, prefix minima, and their infimum over integer schedules | `barrier_square`, `barrier_range`, `budget_step`, `square_completion`, `budget_optimum`, `budget_attainment`, `limiting_ratio`, `den_pos`, `prefix_test`, `prefix_strict`, `threshold_strict`, `threshold_test`, `self_step`, `path_identity`, `path_upper`, `path_fails`, `target_le_published`, `target_le_third`, `target_strict`, `published_lt_half`, `infimum_targets` |
| Algorithm 2, with nondeterministic optimal and feasible choices | `mass_pos`, `prefix_budget`, `reached_pass`, `earlier_failed`, `output_upper` |
| Minimax, marginals, and existence of an output | `avg_push`, `zeroSum_exists`, `saddle_exists`, `restricted_exists`, `restricted_test`, `output_exists` |
| The rational guard game and its unnormalized ideal history | `card_action`, `guard_normalized`, `guard_rational`, `weights_congr`, `state_zero`, `state_step`, `continuous_weights`, `zero_direction`, `avg_scaled`, `avg_scaled_right`, `ideal_rows`, `ideal_future_col`, `ideal_self` |
| Simultaneous strict margins for every prefix and every small guard mass | `choose_handicaps`, `ideal_cell`, `continuous_guard_entry`, `stable_neighborhood`, `guard_parameters` |
| Initialization and the two-action principal subgame | `point_apply`, `pure_of_mass_one`, `guard_saddle`, `guard_initial_unique`, `state_row`, `state_pay`, `stable_fails`, `stable_window`, `pair_decomposition`, `pair_repair` |
| All feasible histories and the attained first exit | `defeats_returns`, `finite_obstruction`, `two_normalized`, `two_cert`, `two_unique`, `two_regret`, `prefix_rational`, `threshold_attained`, `first_exit_attains` |
| Relabeling the witness onto Fin (K+3) and exact optimization statements | `relabel_row`, `relabel_col`, `relabel_saddle`, `relabel_best`, `relabel_regret`, `relabel_B`, `relabel_support`, `relabel_win`, `relabel_feasible`, `relabel_reach`, `relabel_defeats`, `finite_schedule_lower`, `guarantees_iff`, `smallest_target`, `worst_case` |
| Product certificates, general mixing weights, and the ideal-path limit | `product_query`, `squareMass_cons`, `iterated_budget`, `ideal_weights`, `ideal_regret`, `prefix_regrets_tendsto` |
| The saddle gap and guarantees above the infimum | `saddle_optimal`, `limiting_guarantee` |
