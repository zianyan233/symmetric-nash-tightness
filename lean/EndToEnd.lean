import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sion
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Lattice

/-!
# Exact tightness of finite SJF schedules

For a normalized game with shared play, this file proves the finite-schedule
theorem of paper/main.tex.  The main statements are `guarantees_iff`,
`worst_case`, `first_exit_attains`, `finite_schedule_lower` and
`infimum_targets`.  `Reach` records prefixes of Algorithm 2, while
`Returns` records its four possible exits.  `output_exists` establishes
totality from finite minimax.

In the lower bound, choose the rational saddle value and handicap first.
Then continuity gives a neighborhood in the remaining payoff and all K
repair coefficients.  A rational payoff just below the LP cutoff makes
every feasible repair land in this neighborhood.
-/

namespace EndToEnd
noncomputable section

/-! ## Mixed strategies and raw payoffs in the symmetric bimatrix game -/

section Games

open scoped BigOperators

abbrev Mixed (I : Type*) [Fintype I] := ↥(stdSimplex ℝ I)
abbrev Simplex (n : ℕ) := Mixed (Fin n)
abbrev Payoffs (I : Type*) := I → I → ℝ
def Normalized {I : Type*} (A : Payoffs I) := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1
def RationalMatrix {I : Type*} (A : Payoffs I) := ∀ i j, ∃ q : ℚ, A i j = q

/-- The column player's payoff matrix is the transpose of the row player's. -/
structure SymmetricGame (n : ℕ) where
  A : Payoffs (Fin n)
  normalized : Normalized A

variable {I : Type*} [Fintype I]

def avg (p f : I → ℝ) := ∑ i, p i * f i
def row (A : Payoffs I) (p : I → ℝ) (i : I) := avg p (A i)
def col (A : Payoffs I) (p : I → ℝ) (j : I) := avg p (fun i => A i j)
def pay (A : Payoffs I) (p q : I → ℝ) := avg p (row A q)
/-- Pure column deviations use the transpose in the symmetric bimatrix game. -/
theorem shared_column_score (A : Payoffs I) (p : I → ℝ) (i : I) :
    col (fun j k => A k j) p i = row A p i := rfl

def best [Nonempty I] (A : Payoffs I) (p : I → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (row A p)
def regret [Nonempty I] (A : Payoffs I) (p : I → ℝ) := best A p - pay A p p
def isSymmetricEpsNash [Nonempty I] (A : Payoffs I) (p : Mixed I) (e : ℝ) :=
  regret A p ≤ e

def point [DecidableEq I] (i : I) : Mixed I :=
  ⟨fun j => if j = i then 1 else 0, by
    constructor
    · intro j; dsimp only; split <;> norm_num
    · simp⟩

@[simp] theorem avg_point [DecidableEq I] (i : I) (f : I → ℝ) :
    avg (point i) f = f i := by
  change (∑ j, (if j = i then (1:ℝ) else 0)*f j) = _
  simp [ite_mul]
@[simp] theorem row_point [DecidableEq I] (A : Payoffs I) (i j : I) :
    row A (point j) i = A i j := avg_point _ _
@[simp] theorem col_point [DecidableEq I] (A : Payoffs I) (i j : I) :
    col A (point i) j = A i j := avg_point _ _

theorem row_le_best [Nonempty I] (A : Payoffs I) (p : I → ℝ) (i : I) :
    row A p i ≤ best A p := Finset.le_sup' _ (Finset.mem_univ i)
theorem best_le [Nonempty I] {A : Payoffs I} {p : I → ℝ} {r : ℝ}
    (h : ∀ i, row A p i ≤ r) : best A p ≤ r :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem avg_le (p : Mixed I) (f : I → ℝ) (r : ℝ)
    (h : ∀ i, p.val i ≠ 0 → f i ≤ r) : avg p f ≤ r := by
  calc ∑ i, p.val i * f i ≤ ∑ i, p.val i * r := Finset.sum_le_sum fun i _ => by
         by_cases hi : p.val i = 0
         · simp [hi]
         · exact mul_le_mul_of_nonneg_left (h i hi) (p.property.1 i)
       _ = r := by rw [← Finset.sum_mul, p.property.2, one_mul]

theorem le_avg (p : Mixed I) (f : I → ℝ) (r : ℝ)
    (h : ∀ i, p.val i ≠ 0 → r ≤ f i) : r ≤ avg p f := by
  calc r = ∑ i, p.val i * r := by rw [← Finset.sum_mul, p.property.2, one_mul]
       _ ≤ ∑ i, p.val i * f i := Finset.sum_le_sum fun i _ => by
         by_cases hi : p.val i = 0
         · simp [hi]
         · exact mul_le_mul_of_nonneg_left (h i hi) (p.property.1 i)

theorem pay_swap (A : Payoffs I) (p q : I → ℝ) : pay A p q = avg q (col A p) := by
  simp only [pay, row, avg, col, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def blend (β α : ℝ) (p z : I → ℝ) : I → ℝ := fun i => β*p i + α*z i

theorem avg_blend (β α : ℝ) (p z f : I → ℝ) :
    avg (blend β α p z) f = β*avg p f + α*avg z f := by
  simp [avg, blend, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem avg_linear (p f g : I → ℝ) (β α : ℝ) :
    avg p (blend β α f g) = β*avg p f + α*avg p g := by
  simp only [avg, blend, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem row_blend (A : Payoffs I) (β α : ℝ) (p z : I → ℝ) (i : I) :
    row A (blend β α p z) i = β*row A p i + α*row A z i := avg_blend ..
theorem col_blend (A : Payoffs I) (β α : ℝ) (p z : I → ℝ) (j : I) :
    col A (blend β α p z) j = β*col A p j + α*col A z j := avg_blend ..
theorem pay_blend (A : Payoffs I) (β α : ℝ) (p z : I → ℝ) :
    pay A (blend β α p z) (blend β α p z) =
      β^2*pay A p p + α*β*(pay A z p + pay A p z) + α^2*pay A z z := by
  unfold pay
  rw [avg_blend]
  have hr : row A (blend β α p z) = blend β α (row A p) (row A z) :=
    funext (fun i => row_blend A β α p z i)
  rw [hr, avg_linear, avg_linear]
  ring

def mixture (p z : Mixed I) (β α : ℝ) (hb : 0 ≤ β) (ha : 0 ≤ α) (hs : β+α=1) :
    Mixed I := ⟨blend β α p z, fun i => add_nonneg (mul_nonneg hb (p.property.1 i))
      (mul_nonneg ha (z.property.1 i)), by
        simp [blend, Finset.sum_add_distrib, ← Finset.mul_sum, hs]⟩

def Saddle (A : Payoffs I) (x a b : Mixed I) (v : ℝ) :=
  (∀ i j, row A x i - col A x j ≤ v) ∧ (∀ l, v ≤ col A a l - row A b l)

def near [Nonempty I] (A : Payoffs I) (p : I → ℝ) (w : ℝ) (i : I) :=
  best A p - row A p i ≤ w
def OnSet (B : I → Prop) (p : Mixed I) := ∀ i, p.val i ≠ 0 → B i
def WinningRow (A : Payoffs I) (B : I → Prop) (e : ℝ) (w : Mixed I) :=
  OnSet B w ∧ ∀ j, B j → 1-e ≤ col A w j
def Feasible (A : Payoffs I) (B : I → Prop) (e : ℝ) (z : Mixed I) :=
  OnSet B z ∧ ∀ i, B i → row A z i ≤ 1-e

theorem row_bounds {A : Payoffs I} (hA : Normalized A) (p : Mixed I) (i : I) :
    0 ≤ row A p i ∧ row A p i ≤ 1 :=
  ⟨le_avg _ _ _ (fun j _ => (hA i j).1), avg_le _ _ _ (fun j _ => (hA i j).2)⟩

theorem saddle_first [Nonempty I] {A : Payoffs I} {x a b : Mixed I} {v : ℝ}
    (h : Saddle A x a b v) : regret A x ≤ v := by
  apply sub_le_iff_le_add.mpr
  apply best_le
  intro i
  rw [pay_swap]
  have := le_avg x (col A x) (row A x i-v) (fun j _ => by linarith [h.1 i j])
  linarith

theorem saddle_init [Nonempty I] {A : Payoffs I} (hA : Normalized A)
    {x a b : Mixed I} {v e : ℝ} (h : Saddle A x a b v) (hv : e ≤ v) :
    regret A a ≤ 1-2*e ∧ ∀ j, e ≤ col A a j := by
  have hcol (j : I) : v ≤ col A a j := by linarith [h.2 j, (row_bounds hA b j).1]
  have hab : v ≤ pay A a b := by rw [pay_swap]; exact le_avg _ _ _ (fun j _ => hcol j)
  have hdiff : v ≤ avg a (fun i => col A a i-row A b i) :=
    le_avg _ _ _ (fun i _ => h.2 i)
  have heq : avg a (fun i => col A a i-row A b i) = pay A a a - pay A a b := by
    rw [pay_swap A a a]
    simp [avg, pay, mul_sub, Finset.sum_sub_distrib]
  have hm := best_le (fun i => (row_bounds hA a i).2)
  exact ⟨by unfold regret; linarith, fun j => hv.trans (hcol j)⟩

theorem row_exit [Nonempty I] {A : Payoffs I} (hA : Normalized A) {B : I → Prop}
    {e : ℝ} {w : Mixed I} (h : WinningRow A B e w) : regret A w ≤ e := by
  have hself : 1-e ≤ pay A w w := by
    rw [pay_swap]; exact le_avg _ _ _ (fun i hi => h.2 i (h.1 i hi))
  unfold regret
  linarith [best_le (fun i => (row_bounds hA w i).2)]

theorem repair_budget [Nonempty I] {A : Payoffs I} (hA : Normalized A)
    {p z : Mixed I} {e β α w U L : ℝ} (hb : 0 < β) (ha : 0 ≤ α)
    (hs : β+α=1) (hw : β*w=α*e) (hz : Feasible A (near A p w) e z)
    (hU : regret A p ≤ U) (hL : ∀ j, L ≤ col A p j) :
    regret A (blend β α p z) ≤ β^2*U+α*(1-e)+α^2*e-α*β*L ∧
    ∀ j, β*L ≤ col A (blend β α p z) j := by
  have hm : best A (blend β α p z) ≤ β*best A p+α*(1-e) := by
    apply best_le
    intro i
    rw [row_blend]
    by_cases hi : near A p w i
    · exact add_le_add (mul_le_mul_of_nonneg_left (row_le_best A p i) hb.le)
        (mul_le_mul_of_nonneg_left (hz.2 i hi) ha)
    · have hd : w < best A p-row A p i := lt_of_not_ge hi
      nlinarith [mul_lt_mul_of_pos_left hd hb,
        mul_le_mul_of_nonneg_left (row_bounds hA z i).2 ha]
  have hzp : best A p-w ≤ pay A z p := le_avg _ _ _ (fun i hi => by
    have hh : best A p-row A p i ≤ w := hz.1 i hi
    linarith)
  have hpz : L ≤ pay A p z := by rw [pay_swap]; exact le_avg _ _ _ (fun j _ => hL j)
  have hzz : 0 ≤ pay A z z := le_avg _ _ _ (fun i _ => (row_bounds hA z i).1)
  constructor
  · unfold regret at hU ⊢
    rw [pay_blend]
    have hid : β*best A p - α*β*(best A p-w) = β^2*best A p + α^2*e := by
      linear_combination -β*best A p*hs + α*hw
    nlinarith [mul_le_mul_of_nonneg_left hU (sq_nonneg β),
      mul_le_mul_of_nonneg_left (add_le_add hzp hpz) (mul_nonneg ha hb.le),
      mul_nonneg (sq_nonneg α) hzz]
  · intro j
    rw [col_blend]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hL j) hb.le)
      (mul_nonneg ha (le_avg _ _ _ (fun i _ => (hA i j).1)))

end Games

/-! ## Error fractions, prefix minima, and their infimum over integer schedules -/

section Targets

open Filter Topology

def c : ℝ := 1 - 1 / Real.sqrt 2

theorem barrier_square : (1 - c)^2 = 1 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold c
  field_simp
  nlinarith

theorem barrier_range : 0 < c ∧ c < 1 / 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have h₁ : 1 < Real.sqrt 2 := by nlinarith
  have h₂ : Real.sqrt 2 < 3 / 2 := by nlinarith
  unfold c
  constructor <;> field_simp <;> linarith

def budget (e s q : ℝ) : ℝ :=
  (1-e)*(1+s^2)/2 - e*s + (1+e)*q/2

theorem budget_step (e s q α : ℝ) :
    budget e ((1-α)*s) ((1-α)^2*q+α^2) =
      (1-α)^2*budget e s q + α*(1-e) + α^2*e - α*(1-α)*(e*s) := by
  unfold budget
  ring

theorem square_completion (e s : ℝ) :
    2*(1-e)*(budget e s 0-e) = ((1-e)*s-e)^2 + 2*(1-e)^2-1 := by
  unfold budget
  ring

theorem budget_optimum (s : ℝ) : c ≤ budget c s 0 := by
  have h := square_completion c s
  rw [barrier_square] at h
  have hpos : 0 < 2*(1-c) := by linarith [barrier_range.2]
  have hprod : 0 ≤ 2*(1-c)*(budget c s 0-c) := by nlinarith [sq_nonneg ((1-c)*s-c)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hpos)

theorem budget_attainment : budget c (c/(1-c)) 0 = c := by
  have hp : 0 < 1-c := by linarith [barrier_range.2]
  have h := square_completion c (c/(1-c))
  have hm : (1-c)*(c/(1-c)) = c := by field_simp
  rw [barrier_square, hm] at h
  rcases mul_eq_zero.mp (show 2*(1-c)*(budget c (c/(1-c)) 0-c) = 0 by linarith) with h | h
  · exfalso
    exact (mul_pos (by norm_num) hp).ne' h
  · exact sub_eq_zero.mp h

/-- Leading-degree ratio at D/K = 1/sqrt(2). -/
theorem limiting_ratio :
    (2*(1-c)^2+2*(1-c)+1)/(6*(1-c)^2+8*(1-c)+3) = c := by
  rw [barrier_square]
  have hd : 0 < 6*(1/2:ℝ)+8*(1-c)+3 := by linarith [barrier_range.2]
  apply (div_eq_iff hd.ne').mpr
  nlinarith [barrier_square]

def num (D t : ℝ) : ℝ := 2*D^2 + 2*D*t + t*(t+1)
def den (D t : ℝ) : ℝ := 6*D^2 + 8*D*t + t*(3*t-1)
def prefixTarget (D t : ℝ) : ℝ := num D t / den D t

theorem den_pos {D t : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t) : 0 < den D t := by
  unfold den
  nlinarith [mul_nonneg (show 0 ≤ 8*D-1 by linarith) ht, sq_nonneg t,
    sq_nonneg (D-1)]

theorem prefix_test {D t e : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t) :
    budget e (D/(D+t)) (t/(D+t)^2) ≤ e ↔ prefixTarget D t ≤ e := by
  have h : 0 < D+t := by linarith
  have hid : 2*(D+t)^2*(budget e (D/(D+t)) (t/(D+t)^2)-e) =
      num D t-e*den D t := by
    unfold budget num den
    field_simp
    ring
  unfold prefixTarget
  rw [div_le_iff₀ (den_pos hD ht)]
  have hp : 0 < 2*(D+t)^2 := by positivity
  constructor
  · intro hb
    linarith [mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hb)]
  · intro hn
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith [hid]) hp)

theorem prefix_strict {D t : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t) : c < prefixTarget D t := by
  have hid : (1-c)*(num D t-c*den D t) =
      ((1-2*c)*D-c*t)^2 + (1-c)*(1+c)*t + (2*(1-c)^2-1)*(D+t)^2 := by
    unfold num den
    ring
  rw [barrier_square] at hid
  have hc := barrier_range
  have h1 : 0 < 1-c := by linarith [hc.2]
  have h2 : 0 < 1+c := by linarith [hc.1]
  have hprod : 0 < (1-c)*(num D t-c*den D t) := by
    rcases ht.eq_or_lt with hz | hp
    · subst t
      have hd : 0 < (1-2*c)*D := mul_pos (by linarith [hc.2]) (by linarith)
      nlinarith [sq_pos_of_pos hd]
    · nlinarith [mul_pos (mul_pos h1 h2) hp, sq_nonneg ((1-2*c)*D-c*t)]
  exact (lt_div_iff₀ (den_pos hD ht)).mpr
    (sub_pos.mp (pos_of_mul_pos_right hprod h1.le))

/-- Minimum up to and including the horizon. -/
def threshold (D : ℝ) : ℕ → ℝ
  | 0 => prefixTarget D 0
  | K+1 => min (threshold D K) (prefixTarget D (K+1 : ℕ))

theorem threshold_strict {D : ℝ} (hD : 1 ≤ D) (K : ℕ) : c < threshold D K := by
  induction K with
  | zero => exact prefix_strict hD (by norm_num)
  | succ K ih => exact lt_min ih (prefix_strict hD (by positivity))

theorem threshold_test (D e : ℝ) (K : ℕ) :
    threshold D K ≤ e ↔ ∃ t ≤ K, prefixTarget D t ≤ e := by
  induction K with
  | zero => simp [threshold]
  | succ K ih =>
    rw [threshold, min_le_iff, ih]
    constructor
    · rintro (⟨t, ht, he⟩ | he)
      · exact ⟨t, by omega, he⟩
      · exact ⟨K+1, le_rfl, he⟩
    · rintro ⟨t, ht, he⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | h
      · exact Or.inr he
      · exact Or.inl ⟨t, by omega, he⟩

/-- Unnormalized self-payoff on the triangular repair path. -/
def selfMass (D t v d h : ℝ) : ℝ :=
  2*v*D^2 + (1+v)*D*t - d*t + h*t*(t-1)/2

theorem self_step (D t v d h : ℝ) :
    selfMass D (t+1) v d h = selfMass D t v d h + (1+v)*D-d+h*t := by
  unfold selfMass
  ring

def loss (D t e v d h : ℝ) : ℝ :=
  (v-e)*(2*D^2+D*t) + (e-d)*t + (1-e-h)*(D*t+t*(t+1)/2)

theorem path_identity (D t e v d h : ℝ) :
    (D+t)*(D+t*h)-selfMass D t v d h-e*(D+t)^2 =
      (num D t-e*den D t)/2-loss D t e v d h := by
  unfold selfMass num den loss
  ring

theorem path_upper {D t e v d h : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t)
    (hv : e ≤ v) (hd : d ≤ e) (hh : h ≤ 1-e) :
    (D+t)*(D+t*h)-selfMass D t v d h-e*(D+t)^2 ≤ (num D t-e*den D t)/2 := by
  rw [path_identity]
  have hD' : 0 ≤ D := by linarith
  have hl : 0 ≤ loss D t e v d h := by
    unfold loss
    exact add_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hv) (by positivity))
      (mul_nonneg (sub_nonneg.mpr hd) ht))
      (mul_nonneg (sub_nonneg.mpr hh) (by positivity))
  linarith

theorem path_fails {D t e v d h : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t)
    (hmargin : loss D t e v d h < (num D t-e*den D t)/2) :
    e < ((D+t)*(D+t*h)-selfMass D t v d h)/(D+t)^2 := by
  have hp : 0 < D+t := by linarith
  apply (lt_div_iff₀ (sq_pos_of_pos hp)).mpr
  linarith [path_identity D t e v d h]

structure Schedule where
  K : ℕ
  D : ℕ
  hK : 1 ≤ K
  hD : 1 ≤ D

def Schedule.target (S : Schedule) := threshold S.D S.K
def Schedule.published (S : Schedule) := prefixTarget S.D S.K

theorem target_le_published (S : Schedule) : S.target ≤ S.published :=
  (threshold_test _ _ _).2 ⟨S.K, le_rfl, le_rfl⟩

theorem target_le_third (S : Schedule) : S.target ≤ 1/3 := by
  have hD : (0:ℝ) < S.D := by exact_mod_cast S.hD
  apply (threshold_test _ _ _).2
  refine ⟨0, Nat.zero_le _, ?_⟩
  simp [prefixTarget, num, den]
  field_simp
  nlinarith

theorem target_strict (S : Schedule) : c < S.target :=
  threshold_strict (by exact_mod_cast S.hD) _

theorem published_lt_half (S : Schedule) : S.published < 1/2 := by
  have hd : 1 ≤ (S.D:ℝ) := by exact_mod_cast S.hD
  have ht : 1 ≤ (S.K:ℝ) := by exact_mod_cast S.hK
  apply (div_lt_iff₀ (den_pos hd (by linarith : 0 ≤ (S.K:ℝ)))).2
  unfold num den
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by positivity : (0:ℝ) ≤ S.K),
    sq_nonneg (S.D:ℝ), sq_nonneg (S.K:ℝ)]

theorem infimum_targets : sInf (Set.range Schedule.target) = c := by
  have hlow : ∀ S : Schedule, c ≤ S.target := fun S => (target_strict S).le
  have hb : BddBelow (Set.range Schedule.target) := ⟨c, by rintro _ ⟨S,rfl⟩; exact hlow S⟩
  let a := 1-c
  have ha : 0 < a := by dsimp [a]; linarith [barrier_range.2]
  let d (n : ℕ) := ⌊a*(n:ℝ)⌋₊ + 1
  have hf := (tendsto_nat_floor_mul_div_atTop ha.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hr : Tendsto (fun n : ℕ => (d n:ℝ)/(n:ℝ)) atTop (𝓝 a) := by
    simpa [d, Function.comp_def, add_div] using hf.add hu
  let f (x y : ℝ) := (2*x^2+2*x+1+y)/(6*x^2+8*x+3-y)
  have hc : ContinuousAt (fun z : ℝ × ℝ => f z.1 z.2) (a,0) := by
    apply ContinuousAt.div <;> first | fun_prop | (change 6*a^2+8*a+3-0 ≠ 0; nlinarith [sq_nonneg a])
  have hf0 : f a 0 = c := by simpa [f, a] using limiting_ratio
  have hlim := hc.tendsto.comp (hr.prodMk_nhds hu)
  simp only [hf0] at hlim
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    let S : Schedule := ⟨n,d n,hn,by dsimp [d]; omega⟩
    calc sInf (Set.range Schedule.target) ≤ S.target := csInf_le hb ⟨_,rfl⟩
         _ ≤ S.published := target_le_published _
         _ = _ := by
           change prefixTarget (d n) n = f ((d n:ℝ)/n) (1/n)
           have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
           unfold f prefixTarget num den
           field_simp
           ring
  · exact le_csInf ⟨_, ⟨⟨1,1,by decide,by decide⟩,rfl⟩⟩ (by rintro _ ⟨S,rfl⟩; exact hlow S)

end Targets

/-! ## Algorithm 2, with nondeterministic optimal and feasible choices -/

section Algorithm

variable {I : Type*} [Fintype I] [Nonempty I]

def mass (S : Schedule) (t : ℕ) : ℝ := S.D+t
theorem mass_pos (S : Schedule) (t : ℕ) : 0 < mass S t := by
  have h : (0:ℝ) < S.D := by exact_mod_cast S.hD
  unfold mass; positivity
def window (S : Schedule) (e : ℝ) (t : ℕ) := e/mass S t
def B (S : Schedule) (A : Payoffs I) (e : ℝ) (t : ℕ) (p : Mixed I) :=
  near A p (window S e t)
def next (S : Schedule) (t : ℕ) (p z : Mixed I) : Mixed I :=
  mixture p z (mass S t/(mass S t+1)) (1/(mass S t+1))
    (by have := mass_pos S t; positivity) (by have := mass_pos S t; positivity)
    (by have := mass_pos S t; field_simp)

inductive Reach (S : Schedule) (A : Payoffs I) (e : ℝ) : ℕ → Mixed I → Prop
  | start {x a b v} (lp : Saddle A x a b v) (high : e < v) : Reach S A e 0 a
  | repair {t p z} (prev : Reach S A e t p) (time : t < S.K)
      (fails : e < regret A p) (low : ¬ ∃ w, WinningRow A (B S A e t p) e w)
      (feasible : Feasible A (B S A e t p) e z) : Reach S A e (t+1) (next S t p z)

/-- Includes all early exits and the unconditional last return. -/
inductive Returns (S : Schedule) (A : Payoffs I) (e : ℝ) : Mixed I → Prop
  | first {x a b v} (lp : Saddle A x a b v) (small : v ≤ e) : Returns S A e x
  | check {t p} (path : Reach S A e t p) (time : t < S.K) (pass : regret A p ≤ e) :
      Returns S A e p
  | restricted {t p w} (path : Reach S A e t p) (time : t < S.K) (fails : e < regret A p)
      (high : WinningRow A (B S A e t p) e w) : Returns S A e w
  | last {p} (path : Reach S A e S.K p) : Returns S A e p

def Guarantees (S : Schedule) (e : ℝ) := ∀ (n : ℕ) [Nonempty (Fin n)]
  (A : Payoffs (Fin n)), Normalized A → ∀ p, Returns S A e p → isSymmetricEpsNash A p e

theorem prefix_budget {S : Schedule} {A : Payoffs I} (hA : Normalized A)
    {e : ℝ} {t : ℕ} {p : Mixed I} (hr : Reach S A e t p) :
    regret A p ≤ budget e (S.D/mass S t) (t/(mass S t)^2) ∧
    ∀ j, e*(S.D/mass S t) ≤ col A p j := by
  induction hr with
  | start lp high =>
    have hD : (S.D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.hD)
    simpa [mass, hD, budget, show (1-e)*(1+1)/2-e=1-2*e by ring] using saddle_init hA lp high.le
  | @repair t p z _ _ _ _ hz ih =>
    let m := mass S t
    have hm : 0 < m := mass_pos _ _
    have h1 : 0 < m+1 := by linarith
    let a := 1/(m+1)
    let b := m/(m+1)
    have hab : b+a=1 := by dsimp [b,a]; field_simp
    have hnew : mass S (t+1) = m+1 := by simp [m,mass]; ring
    have hw : b*window S e t = a*e := by change m/(m+1)*(e/m) = _; dsimp [a]; field_simp
    obtain ⟨hu,hl⟩ := repair_budget hA (β := b) (α := a) (by dsimp [b]; positivity)
      (by dsimp [a]; positivity) hab hw hz ih.1 ih.2
    have hs : (S.D:ℝ)/(m+1) = b*(S.D/m) := by dsimp [b]; field_simp
    have hq : ((t:ℝ)+1)/(m+1)^2 = b^2*(t/m^2)+a^2 := by dsimp [a,b]; field_simp
    change regret A (blend b a p z) ≤ _ ∧ ∀ j, _ ≤ col A (blend b a p z) j
    rw [hnew, Nat.cast_succ, hs, hq]
    have hstep := budget_step e (S.D/m) (t/m^2) a
    rw [show 1-a=b by linarith] at hstep
    rw [hstep]
    constructor
    · exact hu
    · intro j
      convert hl j using 1; ring

theorem reached_pass {S : Schedule} {A : Payoffs I} (hA : Normalized A)
    {e : ℝ} {t : ℕ} {p : Mixed I} (hr : Reach S A e t p)
    (he : prefixTarget S.D t ≤ e) : regret A p ≤ e :=
  (prefix_budget hA hr).1.trans ((prefix_test (by exact_mod_cast S.hD) (by positivity)).2 he)

theorem earlier_failed {S : Schedule} {A : Payoffs I} (hA : Normalized A)
    {e : ℝ} {t : ℕ} {p : Mixed I} (hr : Reach S A e t p) :
    ∀ j < t, e < prefixTarget S.D j := by
  induction hr with
  | start => omega
  | @repair t p z prev _ fails _ _ ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact ih _ h
    · exact lt_of_not_ge fun h => fails.not_ge (reached_pass hA prev h)

theorem output_upper {S : Schedule} {A : Payoffs I} (hA : Normalized A)
    {e : ℝ} (he : S.target ≤ e) {p : Mixed I} (out : Returns S A e p) :
    isSymmetricEpsNash A p e := by
  cases out with
  | first lp h => exact (saddle_first lp).trans h
  | check _ _ h => exact h
  | restricted _ _ _ h => exact row_exit hA h
  | last hr =>
    obtain ⟨j,hj,he'⟩ := (threshold_test _ _ _).1 he
    rcases hj.lt_or_eq with h | rfl
    · exact False.elim ((earlier_failed hA hr j h).not_ge he')
    · exact reached_pass hA hr he'

end Algorithm

/-! ## Minimax, marginals, and existence of an output -/

section Solves

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Transporting a distribution along a map includes both marginals and
extension by zero from a principal subgame. -/
def push [DecidableEq I] (f : J → I) (p : Mixed J) : Mixed I :=
  ⟨fun i => ∑ j, if f j=i then p j else 0, by
    constructor
    · intro i; apply Finset.sum_nonneg; intro j _; split <;> first | exact p.property.1 _ | exact le_rfl
    · rw [Finset.sum_comm]; simp⟩

theorem avg_push [DecidableEq I] (f : J → I) (p : Mixed J) (g : I → ℝ) :
    avg (push f p) g = avg p (fun j => g (f j)) := by
  change (∑ i, (∑ j, if f j=i then p j else 0)*g i) = _
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [avg]

def zeroSumPay (A : I → J → ℝ) (y : I → ℝ) (x : J → ℝ) := avg y (fun i => avg x (A i))

theorem zeroSum_exists [Nonempty I] [Nonempty J] (A : I → J → ℝ) :
    ∃ (x : Mixed J) (y : Mixed I) (v : ℝ),
      (∀ i, avg x (A i) ≤ v) ∧ (∀ j, v ≤ avg y (fun i => A i j)) := by
  classical
  let X := stdSimplex ℝ J
  let Y := stdSimplex ℝ I
  let f (x : J → ℝ) (y : I → ℝ) := zeroSumPay A y x
  have cx (y) : Continuous (fun x => f x y) := by unfold f zeroSumPay avg; fun_prop
  have cy (x) : Continuous (f x) := by unfold f zeroSumPay avg; fun_prop
  have hx : X.Nonempty := ⟨_,(point (Classical.arbitrary J)).property⟩
  have hy : Y.Nonempty := ⟨_,(point (Classical.arbitrary I)).property⟩
  have qx (y : I → ℝ) : QuasiconvexOn ℝ X (fun x => f x y) := by
    apply ConvexOn.quasiconvexOn
    refine ⟨convex_stdSimplex ..,?_⟩
    intro x _ z _ b a _ _ _
    change avg y (fun i => avg (blend b a x z) (A i)) ≤ _
    simp only [avg_blend]
    exact (avg_linear y (fun i => avg x (A i)) (fun i => avg z (A i)) b a).le
  have qy (x : J → ℝ) : QuasiconcaveOn ℝ Y (f x) := by
    apply ConcaveOn.quasiconcaveOn
    refine ⟨convex_stdSimplex ..,?_⟩
    intro p _ z _ b a _ _ _
    exact (avg_blend b a p z (fun i => avg x (A i))).symm.le
  obtain ⟨x,hx',y,hy',s⟩ := Sion.exists_isSaddlePointOn (f := f) hx
    (convex_stdSimplex ..) (isCompact_stdSimplex ..)
    (fun y _ => (cx y).continuousOn.lowerSemicontinuousOn) (fun y _ => qx y)
    (convex_stdSimplex ..) hy (isCompact_stdSimplex ..)
    (fun x _ => (cy x).continuousOn.upperSemicontinuousOn) (fun x _ => qy x)
  refine ⟨⟨x,hx'⟩,⟨y,hy'⟩,f x y,?_,?_⟩
  · intro i
    have h := s x hx' (point i) (point i).property
    change avg x (A i) ≤ f x y
    simpa [f,zeroSumPay] using h
  · intro j
    have h := s (point j) (point j).property y hy'
    change f x y ≤ avg y (fun i => A i j)
    simpa [f,zeroSumPay] using h
def query (A : Payoffs I) (ij : I × I) (l : I) := A ij.1 l - A l ij.2

theorem saddle_exists [Nonempty I] (A : Payoffs I) : ∃ x a b v, Saddle A x a b v := by
  classical
  obtain ⟨x,y,v,hx,hy⟩ := zeroSum_exists (query A)
  refine ⟨x,push Prod.fst y,push Prod.snd y,v,?_,?_⟩
  · intro i j
    simpa [query,avg,row,col,mul_sub,Finset.sum_sub_distrib] using hx (i,j)
  · intro l
    unfold row col
    rw [avg_push,avg_push]
    simpa [query,avg,mul_sub,Finset.sum_sub_distrib] using hy l

def RestrictedValue (A : Payoffs I) (B : I → Prop) (ρ : ℝ) :=
  (∃ w : Mixed I, OnSet B w ∧ ∀ j, B j → ρ ≤ col A w j) ∧
  (∃ z : Mixed I, OnSet B z ∧ ∀ i, B i → row A z i ≤ ρ)

theorem restricted_exists (A : Payoffs I) (B : I → Prop) (hB : ∃ i,B i) :
    ∃ ρ, RestrictedValue A B ρ := by
  classical
  let : Nonempty {i // B i} := let ⟨i,hi⟩ := hB; ⟨⟨i,hi⟩⟩
  let inc : {i // B i} → I := Subtype.val
  have supp (p : Mixed {i // B i}) : OnSet B (push inc p) := by
    intro i hi; by_contra h
    apply hi; change (∑ j : {j // B j}, if j.val=i then p j else 0) = 0
    apply Finset.sum_eq_zero
    intro j _; rw [if_neg (fun (hj : j.val=i) => h (hj ▸ j.property))]
  obtain ⟨x,y,v,hx,hy⟩ := zeroSum_exists (fun i j : {i // B i} => A i.val j.val)
  refine ⟨v,⟨push inc y,supp _,?_⟩,push inc x,supp _,?_⟩
  · intro j hj
    unfold col; rw [avg_push]; exact hy ⟨j,hj⟩
  · intro i hi
    unfold row; rw [avg_push]; exact hx ⟨i,hi⟩

theorem restricted_test {A : Payoffs I} {B : I → Prop} {ρ e : ℝ} (h : RestrictedValue A B ρ) :
    (∃ w, WinningRow A B e w) ↔ 1-e≤ρ := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨z,hz,hi⟩ := h.2
    calc 1-e ≤ pay A w z := by rw [pay_swap]; exact le_avg _ _ _ (fun j hj => hw.2 j (hz j hj))
         _ ≤ ρ := avg_le _ _ _ (fun i hi' => hi i (hw.1 i hi'))
  · intro hρ
    obtain ⟨w,hw,hj⟩ := h.1
    exact ⟨w,hw,fun j hB => hρ.trans (hj j hB)⟩

theorem output_exists {S : Schedule} {e : ℝ} (he : 0≤e) [Nonempty I] (A : Payoffs I) :
    ∃ p, Returns S A e p := by
  classical
  obtain ⟨x,a,b,v,lp⟩ := saddle_exists A
  by_cases h : v≤e
  · exact ⟨_,Returns.first lp h⟩
  have finish (m t : ℕ) (ht : m+t=S.K) (p : Mixed I) (hr : Reach S A e t p) :
      ∃ q, Returns S A e q := by
    induction m generalizing t p with
    | zero =>
      have := Nat.zero_add t; have ht' : t=S.K := by omega
      exact ⟨_,Returns.last (ht' ▸ hr)⟩
    | succ m ih =>
      have hlt : t<S.K := by omega
      by_cases pass : regret A p≤e
      · exact ⟨_,Returns.check hr hlt pass⟩
      by_cases high : ∃ w, WinningRow A (B S A e t p) e w
      · obtain ⟨w,hw⟩ := high; exact ⟨_,Returns.restricted hr hlt (lt_of_not_ge pass) hw⟩
      have hB : ∃ i,B S A e t p i := by
        obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (row A p)
        refine ⟨i,?_⟩
        change Finset.univ.sup' _ (row A p)-row A p i ≤ e/mass S t
        rw [hi,sub_self]; exact div_nonneg he (mass_pos S t).le
      obtain ⟨ρ,hρ⟩ := restricted_exists A _ hB
      have hρ' := lt_of_not_ge (fun hle => high ((restricted_test hρ).2 hle))
      obtain ⟨z,hz,hi⟩ := hρ.2
      exact ih (t+1) (by omega) _ (Reach.repair hr hlt (lt_of_not_ge pass) high
        ⟨hz,fun i hbi => (hi i hbi).trans hρ'.le⟩)
  exact finish S.K 0 (by omega) a (Reach.start lp (lt_of_not_ge h))

end Solves

/-! ## The rational guard game and its unnormalized ideal history -/

section Witness

open Filter Topology

inductive Action (K : ℕ)
  | a | b | G | repair (i : Fin K)
  deriving DecidableEq, Fintype, Inhabited
open Action

theorem card_action (K : ℕ) : Fintype.card (Action K) = K+3 := by
  let f : Action K ≃ Option (Option (Option (Fin K))) := {
    toFun := fun | a => none | b => some none | G => some (some none)
                 | repair i => some (some (some i))
    invFun := fun | none => a | some none => b | some (some none) => G
                  | some (some (some i)) => repair i
    left_inv := by intro x; cases x <;> rfl
    right_inv := by rintro (_|_|_|i) <;> rfl }
  simp [Fintype.card_congr f]

def guardMatrix (S : Schedule) (v d h Γ : ℝ) : Payoffs (Action S.K)
  | a, a => 2*v
  | a, _ => v
  | b, G => 1
  | G, a => 1
  | G, G => Γ
  | G, repair _ => h
  | repair i, a => 1 - (d + if i.val = 0 then 0 else 1-h)/S.D
  | repair i, repair j => if i.val=j.val+1 then 1 else if j.val+1 < i.val then h else 0
  | _, _ => 0

theorem guard_normalized {S : Schedule} {v d h Γ : ℝ} (hv : 0<v) (hv' : 2*v<1)
    (hd : 0<d) (hd' : d+(1-h)<S.D) (hh : 0<h) (hh' : h<1)
    (hΓ : 0<Γ) (hΓ' : Γ<1) : Normalized (guardMatrix S v d h Γ) := by
  have hD : (0:ℝ)<S.D := by exact_mod_cast S.hD
  intro i j
  cases i <;> cases j <;> simp only [guardMatrix] <;> (try split_ifs) <;>
    constructor <;> first | linarith | (field_simp; nlinarith)

theorem guard_rational (S : Schedule) (v d h Γ : ℚ) :
    RationalMatrix (guardMatrix S v d h Γ) := by
  intro i j
  cases i <;> cases j <;> simp only [guardMatrix] <;> (try split_ifs) <;>
    first | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done) |
            exact ⟨v,rfl⟩ | exact ⟨h,rfl⟩ | exact ⟨Γ,rfl⟩ |
            (refine ⟨2*v, ?_⟩; norm_num; done) |
            (refine ⟨1-(d+0)/S.D, ?_⟩; norm_num; done) |
            (refine ⟨1-(d+(1-h))/S.D, ?_⟩; norm_num)

/-- Unnormalized history. Coordinate q_j is the mass on G in direction j. -/
def direction {K : ℕ} (q : Fin K → ℝ) (i : Fin K) : Action K → ℝ :=
  blend (1-q i) (q i) (point (repair i)) (point G)

def weights (S : Schedule) (q : Fin S.K → ℝ) : ℕ → Action S.K → ℝ
  | 0 => fun i => S.D * (point a : Mixed (Action S.K)) i
  | t+1 => if ht : t < S.K then
      blend 1 1 (weights S q t) (direction q ⟨t,ht⟩)
    else weights S q t

def state (S : Schedule) (q : Fin S.K → ℝ) (t : ℕ) : Action S.K → ℝ :=
  fun i => weights S q t i / mass S t

theorem weights_congr (S : Schedule) {q q' : Fin S.K → ℝ} (t : ℕ)
    (h : ∀ j : Fin S.K, j.val<t → q j=q' j) : weights S q t = weights S q' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [weights, weights, ih (fun j hj => h j (by omega))]
    split
    · rename_i ht; simp [direction,h ⟨t,ht⟩ (Nat.lt_succ_self t)]
    · rfl

theorem state_zero (S : Schedule) (q : Fin S.K → ℝ) : state S q 0 = ⇑(point a) := by
  have hD : (S.D:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt S.hD
  funext i
  simp [state,weights,mass,hD]

theorem state_step (S : Schedule) (q : Fin S.K → ℝ) (t : ℕ) (ht : t<S.K) :
    state S q (t+1) = blend (mass S t/(mass S t+1)) (1/(mass S t+1))
      (state S q t) (direction q ⟨t,ht⟩) := by
  funext i
  have hm := mass_pos S t
  have hs : mass S (t+1) = mass S t+1 := by simp [mass,add_assoc]
  simp only [state,weights, dif_pos ht, blend, hs]
  field_simp

theorem continuous_weights (S : Schedule) (t : ℕ) (i : Action S.K) :
    Continuous (fun q => weights S q t i) := by
  induction t generalizing i with
  | zero => exact continuous_const
  | succ t ih =>
    simp only [weights]
    split
    · dsimp [direction,blend]; fun_prop
    · exact ih i

theorem zero_direction {K : ℕ} (j : Fin K) : direction 0 j = ⇑(point (repair j)) := by
  funext i; simp [direction, blend]

theorem avg_scaled {I : Type*} [Fintype I] (x f : I → ℝ) (c : ℝ) :
    avg (fun i => c*x i) f = c*avg x f := by
  simp only [avg,Finset.mul_sum,mul_assoc]
theorem avg_scaled_right {I : Type*} [Fintype I] (x f : I → ℝ) (c : ℝ) :
    avg x (fun i => c*f i) = c*avg x f := by
  simp only [avg,Finset.mul_sum]
  apply Finset.sum_congr rfl; intros; ring

def idealScore (S : Schedule) (v d h : ℝ) (t : ℕ) : Action S.K → ℝ
  | a => 2*v*S.D+t*v
  | b => 0
  | G => S.D+t*h
  | repair i => S.D + (min t i.val : ℕ)*h - d - (if t < i.val then 1-h else 0)

theorem ideal_rows (S : Schedule) (v d h Γ : ℝ) (t : ℕ) (ht : t ≤ S.K) (i : Action S.K) :
    row (guardMatrix S v d h Γ) (weights S 0 t) i = idealScore S v d h t i := by
  have hD : (S.D:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt S.hD
  induction t with
  | zero =>
    change avg (fun j => (S.D:ℝ)*(point a : Mixed (Action S.K)) j) _ = _
    rw [avg_scaled, avg_point]
    cases i with
    | repair j =>
      simp only [guardMatrix, idealScore, Nat.zero_min, Nat.cast_zero, zero_mul, add_zero]
      by_cases hj : j.val=0 <;> simp [hj, Nat.pos_iff_ne_zero] <;> field_simp; ring
    | _ => simp [guardMatrix,idealScore] <;> ring
  | succ t ih =>
    have hlt : t<S.K := by omega
    rw [weights, dif_pos hlt,row_blend,zero_direction, row_point,ih (by omega)]
    cases i with
    | repair j =>
      simp only [idealScore,guardMatrix]
      rcases lt_trichotomy j.val t with hj | hj | hj
      · simp [Nat.min_eq_right (by omega : j.val≤t), Nat.min_eq_right (by omega : j.val≤t+1),
          show ¬t<j.val by omega, show ¬t+1<j.val by omega, show j.val≠t+1 by omega]
      · simp [hj]
      · by_cases hn : j.val=t+1
        · simp [hn, Nat.cast_succ]; ring
        · simp [Nat.min_eq_left hj.le,
            show t+1<j.val by omega, hj, hn, Nat.cast_succ]; ring
    | _ => simp [idealScore, guardMatrix, Nat.cast_succ] <;> ring

theorem ideal_future_col (S : Schedule) (v d h Γ : ℝ) (t : ℕ) (j : Fin S.K) (ht : t ≤ j.val) :
    col (guardMatrix S v d h Γ) (weights S 0 t) (repair j) = S.D*v := by
  induction t with
  | zero =>
    change avg (fun i => (S.D:ℝ)*(point a : Mixed (Action S.K)) i) _ = _
    rw [avg_scaled, avg_point]; rfl
  | succ t ih =>
    have hlt : t<S.K := by omega
    rw [weights,dif_pos hlt,col_blend,zero_direction,col_point,ih (by omega)]
    simp [guardMatrix,show t≠j.val+1 by omega, show ¬j.val+1<t by omega]

theorem ideal_self (S : Schedule) (v d h Γ : ℝ) (t : ℕ) (ht : t≤S.K) :
    pay (guardMatrix S v d h Γ) (weights S 0 t) (weights S 0 t) =
      selfMass S.D t v d h := by
  let A := guardMatrix S v d h Γ
  induction t with
  | zero =>
    change avg (fun i => (S.D:ℝ)*(point a : Mixed (Action S.K)) i) _ = _
    rw [avg_scaled,avg_point,ideal_rows _ _ _ _ _ 0 (by omega)]
    simp [idealScore,selfMass]; ring
  | succ t ih =>
    have hlt : t<S.K := by omega
    let j : Fin S.K := ⟨t,hlt⟩
    rw [weights, dif_pos hlt, zero_direction, pay_blend, ih (by omega)]
    have h1 : pay A (point (repair j)) (weights S 0 t) = S.D+t*h-d := by
      unfold pay; rw [avg_point,ideal_rows _ _ _ _ _ _ (by omega)]
      simp [idealScore,j]
    have h2 : pay A (weights S 0 t) (point (repair j)) = S.D*v := by
      rw [pay_swap,avg_point,ideal_future_col _ _ _ _ _ _ _ (by simp [j])]
    have h3 : pay A (point (repair j)) (point (repair j)) = 0 := by
      simp [pay,A,guardMatrix]
    rw [h1,h2,h3,Nat.cast_succ,self_step]
    ring

end Witness

/-! ## Simultaneous strict margins for every prefix and every small guard mass -/

section Perturbation

open Filter Topology Action

theorem choose_handicaps (S : Schedule) {e : ℝ} (he : 0<e) (heT : e<S.target) :
    ∃ v d : ℚ, e < v ∧ 2*(v:ℝ)<1-e ∧ 0<(d:ℝ) ∧ (d:ℝ)<e ∧
    ∀ t : Fin (S.K+1), e*(mass S t)^2 <
      mass S t*(S.D+(t:ℝ)*(1-e))-selfMass S.D t v d (1-e) := by
  have he3 := heT.trans_le (target_le_third S)
  have at0 (t : Fin (S.K+1)) : e*(mass S t)^2 <
      mass S t*(S.D+(t:ℝ)*(1-e))-selfMass S.D t e e (1-e) := by
    have ht : e < prefixTarget S.D t := lt_of_not_ge fun ht =>
      heT.not_ge ((threshold_test _ _ _).2 ⟨t, by omega, ht⟩)
    have hden := (lt_div_iff₀ (den_pos (by exact_mod_cast S.hD) (by positivity : 0 ≤ (t:ℝ)))).1 ht
    have hid := path_identity S.D t e e e (1-e)
    simp only [loss, sub_self, zero_mul, add_zero, sub_zero] at hid
    unfold mass
    linarith
  have allnear : ∀ᶠ x : ℝ × ℝ in 𝓝 (e,e), ∀ t : Fin (S.K+1),
      e*(mass S t)^2 < mass S t*(S.D+(t:ℝ)*(1-e))-selfMass S.D t x.1 x.2 (1-e) := by
    rw [Filter.eventually_all]
    intro t
    apply Filter.Tendsto.eventually_lt tendsto_const_nhds _ (at0 t)
    apply ContinuousAt.tendsto
    unfold selfMass; fun_prop
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp allnear
  obtain ⟨v,hv1,hv2⟩ := exists_rat_btwn (show e < min (e+r) ((1-e)/2) by
    apply lt_min <;> linarith)
  obtain ⟨d,hd1,hd2⟩ := exists_rat_btwn (show max (e-r) 0 < e by apply max_lt <;> linarith)
  refine ⟨v,d,hv1,by linarith [min_le_right (e+r) ((1-e)/2)],(le_max_right _ _).trans_lt hd1,
    hd2,good (y := ((v:ℝ),(d:ℝ))) ?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  simp only [Real.dist_eq,abs_lt]
  constructor <;> constructor <;> linarith [min_le_left (e+r) ((1-e)/2),le_max_left (e-r) 0]

def Cell {K : ℕ} (e : ℝ) (t : Fin K) (s : Action K → ℝ) :=
  (s G-e < s (repair t) ∧ s (repair t)<s G) ∧
  ∀ i, i ≠ G → i ≠ repair t → s i < s G-e

theorem ideal_cell (S : Schedule) {v d e : ℝ} (he3 : e<1/3)
    (hv2 : 2*v<1-e) (hd : 0<d) (hde : d<e) (t : Fin S.K) :
    Cell e t (idealScore S v d (1-e) t) := by
  have hD : (1:ℝ) ≤ S.D := by exact_mod_cast S.hD
  have ht : (0:ℝ) ≤ t := by positivity
  constructor
  · simp [idealScore]; constructor <;> linarith
  · intro i hi hi'
    cases i with
    | G => exact (hi rfl).elim
    | a =>
      simp only [idealScore]
      nlinarith [mul_nonneg (sub_nonneg.mpr hD) (show 0≤1-2*v by linarith),
        mul_nonneg ht (show 0≤1-e-v by linarith)]
    | b => simp only [idealScore]; nlinarith [mul_nonneg ht (show 0≤1-e by linarith)]
    | repair j =>
      have hj : j.val ≠ t.val := fun h => hi' (congrArg repair (Fin.ext h))
      rcases lt_or_gt_of_ne hj with h | h
      · have hgap : (j:ℝ)+1 ≤ (t:ℝ) := by exact_mod_cast h
        simp only [idealScore,Nat.min_eq_right h.le, if_neg (not_lt_of_ge h.le),sub_zero]
        nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (show 0≤1-e by linarith)]
      · simp [idealScore,Nat.min_eq_left h.le,h]; linarith

def Stable (S : Schedule) (e : ℝ) (A : Payoffs (Action S.K)) (q : Fin S.K → ℝ) :=
  (∀ t : Fin (S.K+1), e*(mass S t)^2 <
    mass S t*row A (weights S q t) G - pay A (weights S q t) (weights S q t)) ∧
  ∀ t : Fin S.K, Cell e t (row A (weights S q t))

theorem continuous_guard_entry (S : Schedule) (v d Γ : ℝ) (i j : Action S.K) :
    Continuous (fun h => guardMatrix S v d h Γ i j) := by
  cases i <;> cases j <;> simp only [guardMatrix] <;> (try split_ifs) <;> fun_prop

theorem stable_neighborhood (S : Schedule) (e v d Γ : ℝ)
    (h0 : Stable S e (guardMatrix S v d (1-e) Γ) 0) :
    ∀ᶠ x : ℝ × (Fin S.K → ℝ) in 𝓝 (1-e,0), Stable S e (guardMatrix S v d x.1 Γ) x.2 := by
  let X := ℝ × (Fin S.K → ℝ)
  let origin : X := (1-e,0)
  let score (t : ℕ) (i : Action S.K) (x : X) :=
    row (guardMatrix S v d x.1 Γ) (weights S x.2 t) i
  have hscore (t i) : Continuous (score t i) := by
    unfold score row avg
    exact continuous_finsetSum _ fun j _ => ((continuous_weights S t j).comp continuous_snd).mul
      ((continuous_guard_entry S v d Γ i j).comp continuous_fst)
  have hpay (t : ℕ) : Continuous (fun x : X =>
      pay (guardMatrix S v d x.1 Γ) (weights S x.2 t) (weights S x.2 t)) := by
    change Continuous (fun x : X => ∑ i, weights S x.2 t i * score t i x)
    exact continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_weights S t i).comp continuous_snd).mul (hscore t i)
  apply Filter.Eventually.and
  · rw [Filter.eventually_all]
    intro t
    exact tendsto_const_nhds.eventually_lt
      (((continuous_const.mul (hscore t G)).sub (hpay t)).continuousAt (x := origin)) (h0.1 t)
  · rw [Filter.eventually_all]; intro t
    apply Filter.Eventually.and
    · apply Filter.Eventually.and
      · exact ((hscore t G).sub continuous_const).continuousAt.eventually_lt
          (hscore t (repair t)).continuousAt (h0.2 t).1.1
      · exact (hscore t (repair t)).continuousAt.eventually_lt (hscore t G).continuousAt
          (h0.2 t).1.2
    · rw [Filter.eventually_all]; intro i
      by_cases hi : i = G
      · exact Filter.Eventually.of_forall fun _ hn => (hn hi).elim
      by_cases hi' : i = repair t
      · exact Filter.Eventually.of_forall fun _ _ hn => (hn hi').elim
      filter_upwards [(hscore t i).continuousAt.eventually_lt
        ((hscore t G).sub continuous_const).continuousAt ((h0.2 t).2 i hi hi')] with x hx
      exact fun _ _ => hx

theorem guard_parameters (S : Schedule) {e : ℝ} (he : 0<e) (heT : e<S.target) :
    ∃ v d h Γ : ℚ, ∃ r : ℝ, 0<r ∧ e<v ∧ 0<(h:ℝ) ∧ (h:ℝ)<1-e ∧ 1-e<(Γ:ℝ) ∧
      Normalized (guardMatrix S v d h Γ) ∧
      (1-e-h)/((Γ:ℝ)-h)<r ∧
      ∀ q : Fin S.K → ℝ, (∀ j, |q j|<r) → Stable S e (guardMatrix S v d h Γ) q := by
  have he3 := heT.trans_le (target_le_third S)
  obtain ⟨v,d,hve,hv2,hd,hde,hreg⟩ := choose_handicaps S he heT
  obtain ⟨Γ,hΓ,hΓ'⟩ := exists_rat_btwn (show 1-e<1 by linarith)
  have init : Stable S e (guardMatrix S v d (1-e) Γ) 0 := by
    constructor
    · intro t
      rw [ideal_self _ _ _ _ _ _ (by omega), ideal_rows _ _ _ _ _ _ (by omega)]
      exact hreg t
    · intro t
      have hrow := funext (ideal_rows S (v:ℝ) d (1-e) Γ t t.isLt.le)
      rw [hrow]
      exact ideal_cell _ he3 hv2 hd hde t
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp (stable_neighborhood _ _ _ _ _ init)
  let gap := (Γ:ℝ)-(1-e)
  have hg : 0<gap := sub_pos.mpr hΓ
  have hD : (1:ℝ)≤S.D := by exact_mod_cast S.hD
  let low := max (max (max 0 ((1-e)-r)) (1-e-r*gap)) (1+(d:ℝ)-S.D)
  have hlow : low<1-e := by
    simp only [low,max_lt_iff]; exact ⟨⟨⟨by linarith,by linarith⟩,by nlinarith [mul_pos hr hg]⟩,by linarith⟩
  obtain ⟨h,hh1,hh2⟩ := exists_rat_btwn hlow
  have hb := max_lt_iff.mp hh1
  have hc := max_lt_iff.mp hb.1
  have ha := max_lt_iff.mp hc.1
  refine ⟨v,d,h,Γ,r,hr,hve,ha.1,hh2,hΓ,guard_normalized (he.trans hve) (by linarith)
    hd (by linarith [hb.2]) ha.1 (by linarith) (by linarith) hΓ', ?_, ?_⟩
  · apply (div_lt_iff₀ (by linarith)).2
    have := mul_lt_mul_of_pos_left (show gap < (Γ:ℝ)-h by dsimp [gap]; linarith) hr
    linarith [hc.2]
  · intro q hq
    apply ball (y := ((h:ℝ),q))
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ha.2],
      (dist_pi_lt_iff hr).2 (fun j => by simpa [Real.dist_eq] using hq j)⟩

end Perturbation

/-! ## Initialization and the two-action principal subgame -/

section RepairLP

open Action

@[simp] theorem point_apply {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    (point i) j = if j=i then 1 else 0 := rfl

theorem pure_of_mass_one {I : Type*} [Fintype I] [DecidableEq I]
    (p : Mixed I) (i : I) (h : p i=1) : p=point i := by
  apply Subtype.ext; funext j
  change p j = (point i) j
  by_cases hj : j=i
  · simpa [hj] using h
  · have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {j,i}) (t := Finset.univ)
        (Finset.subset_univ _) (fun k _ _ => p.property.1 k)
    have hji : j ∉ ({i} : Finset I) := by simpa using hj
    rw [Finset.sum_insert hji,Finset.sum_singleton,p.property.2] at hs
    simp only [point_apply,if_neg hj]
    change p j + p i ≤ 1 at hs
    exact le_antisymm (by linarith) (p.property.1 j)

theorem guard_saddle {S : Schedule} {v d h Γ : ℝ} (hv : 0≤v)
    (hn : Normalized (guardMatrix S v d h Γ)) :
    Saddle (guardMatrix S v d h Γ) (point b) (point a) (point b) v := by
  constructor
  · intro i j
    rw [row_point,col_point]
    have h1 : guardMatrix S v d h Γ i b ≤ v := by cases i <;> simp [guardMatrix,hv]
    linarith [(hn b j).1]
  · intro i
    rw [row_point,col_point]
    cases i <;> simp [guardMatrix]; linarith

theorem guard_initial_unique {S : Schedule} {v d h Γ val : ℝ} (hv : 0<v)
    (hn : Normalized (guardMatrix S v d h Γ)) {x p y : Mixed (Action S.K)}
    (lp : Saddle (guardMatrix S v d h Γ) x p y val) : val=v ∧ p=point a := by
  let A := guardMatrix S v d h Γ
  have hlow : v ≤ row A x a - col A x b := by
    have eq : row A x a - col A x b = avg x (fun i => A a i - A i b) := by
      simp [row,col,avg,mul_sub,Finset.sum_sub_distrib]
    rw [eq]
    exact le_avg _ _ _ (fun i _ => by cases i <;> simp [A,guardMatrix]; linarith)
  have hb : col A p b = p a*v := by
    change (∑ i, p i*A i b) = _
    rw [Finset.sum_eq_single a]
    · rfl
    · intro i _ hi; cases i <;> simp_all [A,guardMatrix]
    · simp
  have hp := mem_Icc_of_mem_stdSimplex p.property a
  change 0 ≤ p a ∧ p a ≤ 1 at hp
  have hdual := lp.2 b
  change val ≤ col A p b - row A y b at hdual
  rw [hb] at hdual
  have hnon := (row_bounds hn y b).1
  change 0 ≤ row A y b at hnon
  have hvv := hlow.trans (lp.1 a b)
  have hpa : p a=1 := by
    apply le_antisymm hp.2
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hv]
  exact ⟨by rw [hpa] at hdual; linarith, pure_of_mass_one p a hpa⟩

theorem state_row (S : Schedule) (q : Fin S.K → ℝ) (t : ℕ) (A : Payoffs (Action S.K))
    (i : Action S.K) : row A (state S q t) i = row A (weights S q t) i / mass S t := by
  unfold state
  simpa only [row,div_eq_inv_mul] using avg_scaled (weights S q t) (A i) (mass S t)⁻¹

theorem state_pay (S : Schedule) (q : Fin S.K → ℝ) (t : ℕ) (A : Payoffs (Action S.K)) :
    pay A (state S q t) (state S q t) = pay A (weights S q t) (weights S q t)/(mass S t)^2 := by
  have hr := funext (state_row S q t A)
  unfold pay
  rw [hr]
  unfold state
  simp only [div_eq_inv_mul,avg_scaled,avg_scaled_right]
  ring

theorem stable_fails {S : Schedule} {e : ℝ} {A : Payoffs (Action S.K)} {q : Fin S.K → ℝ}
    (hs : Stable S e A q) {t : ℕ} (ht : t≤S.K) : e < regret A (state S q t) := by
  have hm := mass_pos S t
  have h := hs.1 ⟨t,by omega⟩
  change e*(mass S t)^2 < mass S t*row A (weights S q t) G - pay A (weights S q t) (weights S q t) at h
  apply lt_of_lt_of_le _ (sub_le_sub_right (row_le_best A (state S q t) G) _)
  rw [state_row,state_pay]
  field_simp
  nlinarith

theorem stable_window {S : Schedule} {e : ℝ} (he : 0<e) {A : Payoffs (Action S.K)}
    {q : Fin S.K → ℝ} (hs : Stable S e A q) (t : Fin S.K) (i : Action S.K) :
    near A (state S q t) (window S e t) i ↔ i=G ∨ i=repair t := by
  have hm := mass_pos S t
  have hc := hs.2 t
  let s := row A (weights S q t)
  have mx : best A (state S q t) = row A (state S q t) G := by
    apply le_antisymm _ (row_le_best ..)
    apply best_le
    intro j
    rw [state_row,state_row,div_le_div_iff_of_pos_right hm]
    by_cases hj : j=G
    · rw [hj]
    by_cases hj' : j=repair t
    · rw [hj']; exact hc.1.2.le
    · linarith [hc.2 j hj hj']
  unfold near
  rw [mx,state_row,state_row]
  change s G / mass S t - s i / mass S t ≤ e / mass S t ↔ _
  rw [← sub_div,div_le_div_iff_of_pos_right hm]
  by_cases hi : i=G
  · simp [hi,he.le]
  by_cases hj : i=repair t
  · rw [hj]; simp only [or_true,iff_true]; linarith [hc.1.1]
  · simp only [hi,hj,or_false,iff_false,not_le]; linarith [hc.2 i hi hj]

def PairSet {K : ℕ} (t : Fin K) (i : Action K) := i=G ∨ i=repair t

theorem pair_decomposition {K : ℕ} (t : Fin K) (z : Mixed (Action K)) (hz : OnSet (PairSet t) z) :
    ⇑z = blend (1-z G) (z G) (point (repair t)) (point G) := by
  have hz0 (i : Action K) (hg : i ≠ G) (hr : i ≠ repair t) : z i=0 := by
    by_contra hn
    exact (hz i hn).elim hg hr
  have sum : z G + z (repair t) = 1 := by
    have hsum := z.property.2
    change ∑ i, z i = 1 at hsum
    rw [← Finset.sum_subset (Finset.subset_univ ({G,repair t} : Finset _))] at hsum
    · simpa using hsum
    · intro i _ hi; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      exact hz0 i hi.1 hi.2
  funext i
  by_cases hi : i=G
  · simp [hi,blend]
  by_cases hr : i=repair t
  · simp [hr,blend]; linarith
  · simp [hz0 i hi hr,blend,hi,hr]

theorem pair_repair {S : Schedule} {v d h Γ e : ℝ} (t : Fin S.K)
    (hpos : 0≤h) (hh : h<1-e) (hΓ : 1-e<Γ) :
    let A := guardMatrix S v d h Γ
    (¬ ∃ w, WinningRow A (PairSet t) e w) ∧ Feasible A (PairSet t) e (point (repair t)) ∧
    ∀ z, Feasible A (PairSet t) e z → z G ≤ (1-e-h)/(Γ-h) := by
  let A := guardMatrix S v d h Γ
  constructor
  · rintro ⟨w,hw⟩
    have hc := hw.2 (repair t) (Or.inr rfl)
    have upper : col A w (repair t) ≤ max h 0 := avg_le _ _ _ (fun i hi => by
      rcases hw.1 i hi with rfl | rfl <;> simp [A,guardMatrix])
    rw [max_eq_left hpos] at upper
    linarith
  · constructor
    · constructor
      · intro i hi
        by_cases hri : i=repair t
        · exact Or.inr hri
        · exact (hi (by change (point (repair t)) i = 0; simp [hri])).elim
      · intro i hi
        rcases hi with rfl | rfl <;> simp [guardMatrix] <;> linarith
    · intro z hz
      have hc := hz.2 G (Or.inl rfl)
      rw [pair_decomposition t z hz.1,row_blend,row_point,row_point] at hc
      apply (le_div_iff₀ (by linarith)).2
      change (1-z G)*h + z G*Γ ≤ 1-e at hc
      linarith

end RepairLP

/-! ## All feasible histories and the attained first exit -/

section Obstruction

open Action

/-- Universal obstruction, including existence and extendibility of prefixes. -/
def Defeats {I : Type*} [Fintype I] [Nonempty I] (S : Schedule) (A : Payoffs I) (e : ℝ) :=
  (∀ x a b v, Saddle A x a b v → e<v) ∧
  (∀ t ≤ S.K, ∃ p, Reach S A e t p) ∧
  (∀ t p, Reach S A e t p → e<regret A p ∧
    (t<S.K → (¬ ∃ w, WinningRow A (B S A e t p) e w) ∧ ∃ z, Feasible A (B S A e t p) e z))

theorem defeats_returns {I : Type*} [Fintype I] [Nonempty I] {S : Schedule} {A : Payoffs I}
    {e : ℝ} (hd : Defeats S A e) {p} (out : Returns S A e p) :
    Reach S A e S.K p ∧ e<regret A p := by
  cases out with
  | first lp small => exact ((hd.1 _ _ _ _ lp).not_ge small).elim
  | check hr _ pass => exact ((hd.2.2 _ _ hr).1.not_ge pass).elim
  | restricted hr ht _ high => exact ((hd.2.2 _ _ hr).2 ht |>.1 ⟨_,high⟩).elim
  | last hr => exact ⟨hr,(hd.2.2 _ _ hr).1⟩

theorem finite_obstruction (S : Schedule) {e : ℝ} (he : 0<e) (heT : e<S.target) :
    ∃ A : Payoffs (Action S.K), RationalMatrix A ∧ Normalized A ∧ Defeats S A e := by
  obtain ⟨v,d,h,Γ,r,hr,hv,hh,hh',hΓ,hn,hbound,hs⟩ := guard_parameters S he heT
  let A := guardMatrix S (v:ℝ) d h Γ
  have hp : ∀ (t : ℕ) (p : Mixed (Action S.K)), Reach S A e t p →
      ∃ q : Fin S.K → ℝ, (∀ j, |q j|<r) ∧ ⇑p=state S q t := by
    intro t p path
    induction path with
    | start lp _ =>
      obtain ⟨_,rfl⟩ := guard_initial_unique (he.trans hv) hn lp
      exact ⟨0,fun _ => by simpa using hr, (state_zero S 0).symm⟩
    | @repair t p z _ ht _ _ hz ih =>
      obtain ⟨q,hq,hp⟩ := ih
      let j : Fin S.K := ⟨t,ht⟩
      have hB : B S A e t p = PairSet j := by
        funext i; apply propext
        change near A p (window S e t) i ↔ _
        rw [hp]; exact stable_window he (hs q hq) j i
      rw [hB] at hz
      have hzbound := ((pair_repair (v := (v:ℝ)) (d := (d:ℝ)) j hh.le hh' hΓ).2.2 z hz).trans_lt hbound
      let q' := Function.update q j (z G)
      have hq' (i) : |q' i|<r := by
        by_cases hi : i=j
        · subst i; simpa [q',abs_of_nonneg (show 0 ≤ z G from z.property.1 G)] using hzbound
        · simpa [q',Function.update_of_ne hi] using hq i
      have same : state S q t = state S q' t := by
        have hw := weights_congr S (q := q) (q' := q') t (by
          intro i hi
          have hij : i≠j := by rintro rfl; exact (Nat.lt_irrefl _ hi)
          simp [q',Function.update_of_ne hij])
        unfold state; rw [hw]
      refine ⟨q',hq',?_⟩
      rw [state_step S q' t ht]
      change blend _ _ (⇑p) (⇑z) = _
      rw [hp,same]
      have hz' : ⇑z = direction q' j := by
        rw [pair_decomposition j z hz.1]
        simp [direction,q']
      rw [hz']
  have htime {t : ℕ} {p} (hpath : Reach S A e t p) : t≤S.K := by
    cases hpath with
    | start => omega
    | repair _ ht _ _ _ => omega
  have bad (t : ℕ) (p) (hpath : Reach S A e t p) :
      e<regret A p ∧ (t<S.K → (¬ ∃ w, WinningRow A (B S A e t p) e w) ∧
          ∃ z, Feasible A (B S A e t p) e z) := by
    obtain ⟨q,hq,ep⟩ := hp t p hpath
    constructor
    · rw [ep]; exact stable_fails (hs q hq) (htime hpath)
    · intro ht
      let j : Fin S.K := ⟨t,ht⟩
      have hB : B S A e t p = PairSet j := by
        funext i; apply propext
        change near A p (window S e t) i ↔ _
        rw [ep]; exact stable_window he (hs q hq) j i
      rw [hB]
      have step := pair_repair (v := (v:ℝ)) (d := (d:ℝ)) j hh.le hh' hΓ
      exact ⟨step.1,_,step.2.1⟩
  refine ⟨A,guard_rational S v d h Γ,hn,?_,?_,bad⟩
  · intro x p y val lp
    rw [(guard_initial_unique (he.trans hv) hn lp).1]; exact hv
  · intro t ht
    induction t with
    | zero => exact ⟨_,Reach.start (guard_saddle (he.trans hv).le hn) hv⟩
    | succ t ih =>
      obtain ⟨p,path⟩ := ih (by omega)
      obtain ⟨fail,loop⟩ := bad _ _ path
      obtain ⟨low,z,hz⟩ := loop (by omega)
      exact ⟨_,Reach.repair path (by omega) fail low hz⟩

def twoMatrix (v : ℝ) : Payoffs (Fin 2) := fun i j =>
  if i=0 then (if j=0 then 1 else v) else 0

theorem two_normalized {v : ℝ} (hv : 0<v) (hv' : v<1/2) : Normalized (twoMatrix v) := by
  intro i j; unfold twoMatrix; split_ifs <;> constructor <;> linarith

theorem two_cert {v : ℝ} (hv : 0<v) (hv' : v<1/2) :
    Saddle (twoMatrix v) (point 1) (point 0) (point 1) v := by
  constructor
  · intro i j; simp [twoMatrix]; split_ifs <;> linarith
  · intro l; simp [twoMatrix]; split_ifs <;> linarith

theorem two_unique {v val : ℝ} (hv : 0<v) (hv' : v<1/2) {x a b : Simplex 2}
    (lp : Saddle (twoMatrix v) x a b val) : val=v ∧ x=point 1 := by
  have hx := x.property.2
  change ∑ i, x i = 1 at hx
  rw [Fin.sum_univ_two] at hx
  have h0 := lp.1 0 1
  have h1 := lp.2 1
  simp [row,col,avg,Fin.sum_univ_two,twoMatrix] at h0 h1
  have ha := (mem_Icc_of_mem_stdSimplex a.property 0).2
  change a 0 ≤ 1 at ha
  have hle : val≤v := by nlinarith [mul_le_mul_of_nonneg_right ha hv.le]
  have hcond : 0<1-2*v := by linarith
  have hm : x 0=0 := by
    apply le_antisymm _ (x.property.1 0)
    by_contra! h
    change 0 < x 0 at h
    nlinarith [mul_pos h hcond,congrArg (fun t => t*v) hx]
  rw [hm,zero_add] at hx
  exact ⟨by rw [hm,hx] at h0; linarith, pure_of_mass_one x 1 hx⟩

theorem two_regret {v : ℝ} (hv : 0<v) : regret (twoMatrix v) (point 1) = v := by
  have hbest : best (twoMatrix v) (point 1) = v := by
    apply le_antisymm
    · apply best_le; intro i; simp [twoMatrix]; split_ifs <;> linarith
    · simpa [twoMatrix] using row_le_best (twoMatrix v) (point 1) 0
  simp [regret,hbest,pay,twoMatrix]

def rationalPrefix (D t : ℕ) : ℚ :=
  (2*(D:ℚ)^2+2*D*t+t*(t+1))/(6*(D:ℚ)^2+8*D*t+t*(3*(t:ℚ)-1))

theorem prefix_rational (D t : ℕ) : prefixTarget D t = (rationalPrefix D t : ℚ) := by
  simp [rationalPrefix,prefixTarget,num,den]

theorem threshold_attained (D : ℝ) (K : ℕ) : ∃ t≤K, threshold D K=prefixTarget D t := by
  induction K with
  | zero => exact ⟨0,le_rfl,by simp [threshold]⟩
  | succ K ih =>
    rw [threshold]
    rcases le_total (threshold D K) (prefixTarget D (K+1 : ℕ)) with h | h
    · rw [min_eq_left h]; obtain ⟨t,ht,eq⟩ := ih; exact ⟨t,by omega,eq⟩
    · exact ⟨_,le_rfl,min_eq_right h⟩

theorem first_exit_attains (S : Schedule) {v : ℝ} (which : v=S.published ∨ v=S.target) :
    ∃ A : Payoffs (Fin 2), RationalMatrix A ∧ Normalized A ∧
      (∃ x a b, Saddle A x a b v) ∧
      (∀ x a b val, Saddle A x a b val → val=v ∧ regret A x=v) ∧
      (∃ x, Returns S A v x ∧ regret A x=v) := by
  have bounds : 0<v ∧ v<1/2 := by
    rcases which with rfl | rfl
    · exact ⟨barrier_range.1.trans_le ((target_strict S).le.trans (target_le_published S)),
        published_lt_half S⟩
    · exact ⟨barrier_range.1.trans (target_strict S),(target_le_published S).trans_lt (published_lt_half S)⟩
  have rat : ∃ q : ℚ, v=q := by
    rcases which with rfl | rfl
    · exact ⟨_,prefix_rational _ _⟩
    · obtain ⟨t,_,ht⟩ := threshold_attained (S.D:ℝ) S.K
      exact ⟨_,ht.trans (prefix_rational _ _)⟩
  have lp := two_cert bounds.1 bounds.2
  refine ⟨twoMatrix v,?_,two_normalized bounds.1 bounds.2,⟨_,_,_,lp⟩,?_,
    ⟨_,Returns.first lp le_rfl,two_regret bounds.1⟩⟩
  · intro i j; unfold twoMatrix
    split_ifs <;> first | exact rat | exact ⟨1,Rat.cast_one.symm⟩ | exact ⟨0,Rat.cast_zero.symm⟩
  · intro x a b val hlp
    obtain ⟨rfl,rfl⟩ := two_unique bounds.1 bounds.2 hlp
    exact ⟨rfl,two_regret bounds.1⟩

end Obstruction

/-! ## Relabeling the witness onto Fin (K+3) and exact optimization statements -/

section FiniteSchedules

variable {I J : Type*} [Fintype I] [Fintype J]

def relabel (f : I ≃ J) (A : Payoffs J) : Payoffs I := fun i j => A (f i) (f j)
def relabelMix (f : I ≃ J) : Mixed J ≃ Mixed I where
  toFun p := ⟨fun i => p (f i),fun i => p.property.1 _, (f.sum_comp _).trans p.property.2⟩
  invFun p := ⟨fun j => p (f.symm j),fun j => p.property.1 _, (f.symm.sum_comp _).trans p.property.2⟩
  left_inv p := by apply Subtype.ext; funext i; change p (f (f.symm i))=p i; simp
  right_inv p := by apply Subtype.ext; funext i; change p (f.symm (f i))=p i; simp

theorem relabel_row (f : I ≃ J) (A : Payoffs J) (p : Mixed J) (i : I) :
    row (relabel f A) (relabelMix f p) i = row A p (f i) :=
  f.sum_comp (fun j => p j*A (f i) j)
theorem relabel_col (f : I ≃ J) (A : Payoffs J) (p : Mixed J) (i : I) :
    col (relabel f A) (relabelMix f p) i = col A p (f i) :=
  f.sum_comp (fun j => p j*A j (f i))
theorem relabel_saddle (f : I ≃ J) (A : Payoffs J) (x a b : Mixed J) (v : ℝ) :
    Saddle (relabel f A) (relabelMix f x) (relabelMix f a) (relabelMix f b) v ↔
    Saddle A x a b v := by
  simp only [Saddle,relabel_row,relabel_col,f.surjective.forall]

variable [Nonempty I] [Nonempty J]

theorem relabel_best (f : I ≃ J) (A : Payoffs J) (p : Mixed J) :
    best (relabel f A) (relabelMix f p) = best A p := by
  apply le_antisymm
  · apply best_le; intro i; rw [relabel_row]; exact row_le_best ..
  · apply best_le; intro j
    obtain ⟨i,rfl⟩ := f.surjective j; rw [← relabel_row f]; exact row_le_best ..

theorem relabel_regret (f : I ≃ J) (A : Payoffs J) (p : Mixed J) :
    regret (relabel f A) (relabelMix f p) = regret A p := by
  have hp : pay (relabel f A) (relabelMix f p) (relabelMix f p) = pay A p p := by
    unfold pay avg
    simp only [relabel_row]
    exact f.sum_comp (fun i => p i*row A p i)
  simp only [regret,relabel_best,hp]

theorem relabel_B (f : I ≃ J) (S : Schedule) (A : Payoffs J) (e : ℝ) (t : ℕ) (p : Mixed J)
    (i : I) : B S (relabel f A) e t (relabelMix f p) i ↔ B S A e t p (f i) := by
  simp only [B,near,relabel_best,relabel_row]

omit [Nonempty I] [Nonempty J] in
theorem relabel_support (f : I ≃ J) (C : I → Prop) (D : J → Prop) (h : ∀ i,C i↔D (f i))
    (z : Mixed J) : OnSet C (relabelMix f z) ↔ OnSet D z := by
  change (∀ i, z (f i) ≠ 0 → C i) ↔ (∀ j, z j ≠ 0 → D j)
  simp only [h,f.surjective.forall]

theorem relabel_win (f : I ≃ J) (S : Schedule) (A : Payoffs J) (e : ℝ) (t : ℕ) (p w : Mixed J) :
    WinningRow (relabel f A) (B S (relabel f A) e t (relabelMix f p)) e (relabelMix f w) ↔
      WinningRow A (B S A e t p) e w := by
  simp only [WinningRow, relabel_support _ _ _ (relabel_B f S A e t p),relabel_col,relabel_B,
    f.surjective.forall]
theorem relabel_feasible (f : I ≃ J) (S : Schedule) (A : Payoffs J) (e : ℝ) (t : ℕ) (p z : Mixed J) :
    Feasible (relabel f A) (B S (relabel f A) e t (relabelMix f p)) e (relabelMix f z) ↔
      Feasible A (B S A e t p) e z := by
  simp only [Feasible, relabel_support _ _ _ (relabel_B f S A e t p),relabel_row,relabel_B,
    f.surjective.forall]

theorem relabel_reach (f : I ≃ J) {S : Schedule} {A : Payoffs J} {e : ℝ} {t : ℕ} {p : Mixed J}
    (path : Reach S A e t p) : Reach S (relabel f A) e t (relabelMix f p) := by
  induction path with
  | start lp h => exact Reach.start ((relabel_saddle ..).2 lp) h
  | @repair t p z _ ht hf hn hz ih =>
    have eq : relabelMix f (next S t p z) = next S t (relabelMix f p) (relabelMix f z) := rfl
    rw [eq]
    apply Reach.repair ih ht (by rwa [relabel_regret]) _ ((relabel_feasible ..).2 hz)
    rintro ⟨w,hw⟩
    obtain ⟨w,rfl⟩ := (relabelMix f).surjective w
    exact hn ⟨_,(relabel_win ..).1 hw⟩

theorem relabel_defeats (f : I ≃ J) {S : Schedule} {A : Payoffs J} {e : ℝ}
    (hd : Defeats S A e) : Defeats S (relabel f A) e := by
  constructor
  · intro x a b v h
    obtain ⟨x,rfl⟩ := (relabelMix f).surjective x
    obtain ⟨a,rfl⟩ := (relabelMix f).surjective a
    obtain ⟨b,rfl⟩ := (relabelMix f).surjective b
    exact hd.1 _ _ _ _ ((relabel_saddle ..).1 h)
  constructor
  · intro t ht; obtain ⟨p,hp⟩ := hd.2.1 t ht; exact ⟨_,relabel_reach f hp⟩
  · intro t p hp
    obtain ⟨p,rfl⟩ := (relabelMix f).surjective p
    have back := relabel_reach f.symm hp
    have eqA : relabel f.symm (relabel f A)=A := by funext i j; simp [relabel]
    have eqp : relabelMix f.symm (relabelMix f p)=p := (relabelMix f).left_inv p
    rw [eqA,eqp] at back
    obtain ⟨hfail,loop⟩ := hd.2.2 t p back
    refine ⟨by rwa [relabel_regret],?_⟩
    intro ht; obtain ⟨hl,z,hz⟩ := loop ht
    refine ⟨?_,_,(relabel_feasible ..).2 hz⟩
    rintro ⟨w,hw⟩; obtain ⟨w,rfl⟩ := (relabelMix f).surjective w
    exact hl ⟨_,(relabel_win ..).1 hw⟩

theorem finite_schedule_lower (S : Schedule) {e : ℝ} (he : 0<e) (heT : e<S.target) :
    ∃ A : Payoffs (Fin (S.K+3)), RationalMatrix A ∧ Normalized A ∧ Defeats S A e := by
  obtain ⟨A,hr,hn,hd⟩ := finite_obstruction S he heT
  let f := (Fintype.equivFinOfCardEq (card_action S.K)).symm
  exact ⟨relabel f A,fun i j => hr _ _,fun i j => hn _ _,relabel_defeats f hd⟩

theorem guarantees_iff (S : Schedule) {e : ℝ} (he : 0<e) : Guarantees S e ↔ S.target≤e := by
  constructor
  · intro h; by_contra! hlt
    obtain ⟨A,_,hn,hd⟩ := finite_schedule_lower S he hlt
    obtain ⟨p,hp⟩ := hd.2.1 S.K le_rfl
    exact (hd.2.2 _ _ hp).1.not_ge (h _ A hn p (Returns.last hp))
  · intro h _ _ _ hA _ out; exact output_upper hA h out

theorem smallest_target (S : Schedule) : IsLeast {e : ℝ | 0<e ∧ Guarantees S e} S.target := by
  have ht := barrier_range.1.trans (target_strict S)
  exact ⟨⟨ht,(guarantees_iff S ht).2 le_rfl⟩,fun _ h => (guarantees_iff S h.1).1 h.2⟩

def outputRegrets (S : Schedule) (e : ℝ) : Set ℝ := {r | ∃ (n : ℕ) (_ : NeZero n)
    (A : Payoffs (Fin n)) (p : Simplex n), Normalized A ∧ Returns S A e p ∧ regret A p=r}

theorem worst_case (S : Schedule) {e : ℝ} (h : e=S.published ∨ e=S.target) :
    IsGreatest (outputRegrets S e) e := by
  obtain ⟨A,_,hn,_,_,p,ret,eq⟩ := first_exit_attains S h
  have ht : S.target ≤ e := h.elim (fun eq => eq ▸ target_le_published S) (fun eq => eq.ge)
  refine ⟨⟨2,inferInstance,A,p,hn,ret,eq⟩,?_⟩
  rintro _ ⟨n,inst,A,x,hn,hr,rfl⟩
  exact output_upper hn ht hr

end FiniteSchedules

/-! ## Product certificates, general mixing weights, and the ideal-path limit -/

section Formulas

open Filter Topology Action

def productRow {I : Type*} [Fintype I] (a b : Mixed I) : Mixed (I×I) :=
  ⟨fun ij => a ij.1*b ij.2,fun ij => mul_nonneg (a.property.1 _) (b.property.1 _), by
    rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum]⟩

theorem product_query {I : Type*} [Fintype I] (A : Payoffs I) (a b : Mixed I) (l : I) :
    avg (productRow a b) (fun ij => query A ij l) = col A a l - row A b l := by
  change (∑ ij : I×I, a ij.1*b ij.2*(A ij.1 l-A l ij.2)) = _
  rw [Fintype.sum_prod_type]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · change (∑ i, ∑ j, a i*b j*A i l) = ∑ i, a i*A i l
    simp_rw [show ∀ i j, a i*b j*A i l=(a i*A i l)*b j by intros; ring]
    simp [← Finset.mul_sum]
  · change (∑ i, ∑ j, a i*b j*A l j) = ∑ j, b j*A l j
    simp_rw [mul_assoc]
    simp [← Finset.mul_sum,← Finset.sum_mul]

def squareMass (ws : List ℝ) := (ws.map (·^2)).sum

theorem squareMass_cons (β α : ℝ) (ws : List ℝ) :
    squareMass (α :: ws.map (β*·))=β^2*squareMass ws+α^2 := by
  induction ws with
  | nil => simp [squareMass]
  | cons w ws ih =>
    simp only [squareMass,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih,show β^2*(w^2+(ws.map (·^2)).sum)=
      (β*w)^2+β^2*(ws.map (·^2)).sum by ring]

/-- The weights are the surviving masses, with the latest repair first. -/
inductive WeightedHistory {I : Type*} [Fintype I] [Nonempty I] (A : Payoffs I) (e : ℝ) :
    Mixed I → ℝ → List ℝ → Prop
  | start {x a b v} (lp : Saddle A x a b v) (high : e<v) : WeightedHistory A e a 1 []
  | step {p z s ws} (prev : WeightedHistory A e p s ws) (α : ℝ) (ha : 0<α) (hb : α<1)
      (hz : Feasible A (near A p (α*e/(1-α))) e z) :
      WeightedHistory A e (mixture p z (1-α) α (by linarith) ha.le (by ring))
        ((1-α)*s) (α :: ws.map ((1-α)*·))

theorem iterated_budget {I : Type*} [Fintype I] [Nonempty I] {A : Payoffs I} (hA : Normalized A)
    {e s : ℝ} {p : Mixed I} {ws : List ℝ} (path : WeightedHistory A e p s ws) :
    regret A p ≤ budget e s (squareMass ws) ∧ ∀ j, e*s≤col A p j := by
  induction path with
  | start lp high =>
    simpa [squareMass,budget,show (1-e)*(1+1)/2-e=1-2*e by ring] using saddle_init hA lp high.le
  | step _ α ha hb hz ih =>
    have hβ : 0<1-α := by linarith
    have hw : (1-α)*(α*e/(1-α))=α*e := by field_simp
    obtain ⟨hu,hl⟩ := repair_budget hA hβ ha.le (by ring) hw hz ih.1 ih.2
    rw [squareMass_cons,budget_step]
    exact ⟨hu,fun j => by convert hl j using 1 <;> first | rfl | ring⟩

theorem ideal_weights (S : Schedule) {t : ℕ} (ht : t≤S.K) (i : Action S.K) :
    weights S 0 t i = match i with
    | a => (S.D:ℝ)
    | repair j => if j.val<t then 1 else 0
    | _ => 0 := by
  induction t with
  | zero =>
    cases i <;> simp [weights]
  | succ t ih =>
    have hlt : t<S.K := by omega
    rw [weights,dif_pos hlt,zero_direction]
    simp only [blend,one_mul,ih (by omega)]
    cases i with
    | repair j =>
      simp only [point_apply,Action.repair.injEq,Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    | _ => simp

theorem ideal_regret (S : Schedule) {v d h Γ : ℝ} (hv : 2*v≤1) (hvh : v≤h)
    (hd : 0≤d) (hh : 0≤h) (hh' : h≤1) {t : ℕ} (ht : t≤S.K) :
    regret (guardMatrix S v d h Γ) (state S 0 t) =
      (S.D+t*h)/mass S t - selfMass S.D t v d h/(mass S t)^2 := by
  let A := guardMatrix S v d h Γ
  have hG : best A (state S 0 t) = row A (state S 0 t) G := by
    apply le_antisymm _ (row_le_best ..)
    apply best_le
    intro i
    rw [state_row,state_row,div_le_div_iff_of_pos_right (mass_pos ..),ideal_rows _ _ _ _ _ _ ht,
      ideal_rows _ _ _ _ _ _ ht]
    cases i with
    | a =>
      unfold idealScore
      nlinarith [mul_le_mul_of_nonneg_right hv (by positivity : 0≤(S.D:ℝ)),
        mul_le_mul_of_nonneg_left hvh (by positivity : 0≤(t:ℝ))]
    | b => dsimp [idealScore]; positivity
    | G => rfl
    | repair j =>
      have hm : ((min t j.val : ℕ):ℝ) ≤ (t:ℝ) := by exact_mod_cast min_le_left t j.val
      simp only [idealScore]; split_ifs <;> linarith [mul_le_mul_of_nonneg_right hm hh]
  unfold regret
  rw [hG,state_row,ideal_rows _ _ _ _ _ _ ht,state_pay,ideal_self _ _ _ _ _ _ ht]
  rfl

/-- Convergence is in the product topology on the whole finite prefix vector. -/
theorem prefix_regrets_tendsto (S : Schedule) {e Γ : ℝ} (he : 0<e) (heT : e<S.target) :
    Tendsto (fun u : ℝ × ℝ × ℝ => fun t : Fin (S.K+1) =>
      regret (guardMatrix S u.1 u.2.1 u.2.2 Γ) (state S 0 t))
      (𝓝 (e,e,1-e)) (𝓝 (fun t => budget e (S.D/mass S t) (t/(mass S t)^2))) := by
  rw [tendsto_pi_nhds]
  intro t
  let p := state S 0 t
  let A (u : ℝ × ℝ × ℝ) := guardMatrix S u.1 u.2.1 u.2.2 Γ
  have hc (i j) : Continuous (fun u => A u i j) := by
    cases i <;> cases j <;> simp only [A,guardMatrix] <;> (try split_ifs) <;> fun_prop
  have hr (i) : Continuous (fun u => row (A u) p i) :=
    continuous_finsetSum Finset.univ (fun j _ => (continuous_const (y := p j)).mul (hc i j))
  have hbest : Continuous (fun u => best (A u) p) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => hr i)
  have hcont := hbest.sub (continuous_finsetSum Finset.univ (fun i _ => (continuous_const (y := p i)).mul (hr i)))
  have hlim : Tendsto (fun u => regret (A u) p) (𝓝 (e,e,1-e)) (𝓝 (regret (A (e,e,1-e)) p)) :=
    hcont.continuousAt
  change Tendsto (fun u => regret (A u) p) _ _
  convert hlim using 2
  have he3 := heT.trans_le (target_le_third S)
  dsimp only [A,p]
  rw [ideal_regret S (by linarith) (by linarith) he.le (by linarith) (by linarith) (by omega)]
  have hm := mass_pos S t
  unfold mass at hm ⊢
  unfold budget selfMass
  field_simp
  ring

end Formulas

/-! ## The saddle gap and guarantees above the infimum -/

section Optimality

variable {I : Type*} [Fintype I] [Nonempty I]

def minColumn (A : Payoffs I) (x : Mixed I) :=
  Finset.univ.inf' Finset.univ_nonempty (col A x)
def saddleGap (A : Payoffs I) (x : Mixed I) := best A x - minColumn A x

theorem saddle_optimal {A : Payoffs I} {x a b : Mixed I} {v : ℝ} (lp : Saddle A x a b v) :
    saddleGap A x=v ∧ ∀ y : Mixed I, v≤saddleGap A y := by
  have lower (y : Mixed I) : v≤saddleGap A y := by
    have hdiff := le_avg y (fun l => col A a l - row A b l) v (fun l _ => lp.2 l)
    have heq : avg y (fun l => col A a l - row A b l)=pay A a y-pay A y b := by
      rw [pay_swap A a y]; simp only [pay,avg,mul_sub,Finset.sum_sub_distrib]
    rw [heq] at hdiff
    have hmax : pay A a y≤best A y := avg_le _ _ _ (fun i _ => row_le_best ..)
    have hmin : minColumn A y≤pay A y b := by
      rw [pay_swap]; exact le_avg _ _ _ (fun j _ => Finset.inf'_le _ (Finset.mem_univ j))
    unfold saddleGap; linarith
  refine ⟨le_antisymm ?_ (lower x),lower⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (row A x)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (col A x)
  unfold saddleGap best minColumn
  rw [hi,hj]; exact lp.1 i j

theorem limiting_guarantee (δ : ℝ) (hδ : 0<δ) : ∃ S : Schedule, Guarantees S (c+δ) := by
  have hep : 0<c+δ := add_pos barrier_range.1 hδ
  by_contra! h
  have low : c+δ ≤ sInf (Set.range Schedule.target) := by
    refine le_csInf (s := Set.range Schedule.target) ⟨_,⟨⟨1,1,by decide,by decide⟩,rfl⟩⟩ ?_
    rintro _ ⟨S,rfl⟩
    exact (lt_of_not_ge (fun hle => h S ((guarantees_iff S hep).2 hle))).le
  rw [infimum_targets] at low
  linarith

end Optimality

end
end EndToEnd

/-! ## Kernel dependency reports -/

#print axioms EndToEnd.shared_column_score
#print axioms EndToEnd.avg_point
#print axioms EndToEnd.row_point
#print axioms EndToEnd.col_point
#print axioms EndToEnd.row_le_best
#print axioms EndToEnd.best_le
#print axioms EndToEnd.avg_le
#print axioms EndToEnd.le_avg
#print axioms EndToEnd.pay_swap
#print axioms EndToEnd.avg_blend
#print axioms EndToEnd.avg_linear
#print axioms EndToEnd.row_blend
#print axioms EndToEnd.col_blend
#print axioms EndToEnd.pay_blend
#print axioms EndToEnd.row_bounds
#print axioms EndToEnd.saddle_first
#print axioms EndToEnd.saddle_init
#print axioms EndToEnd.row_exit
#print axioms EndToEnd.repair_budget
#print axioms EndToEnd.barrier_square
#print axioms EndToEnd.barrier_range
#print axioms EndToEnd.budget_step
#print axioms EndToEnd.square_completion
#print axioms EndToEnd.budget_optimum
#print axioms EndToEnd.budget_attainment
#print axioms EndToEnd.limiting_ratio
#print axioms EndToEnd.den_pos
#print axioms EndToEnd.prefix_test
#print axioms EndToEnd.prefix_strict
#print axioms EndToEnd.threshold_strict
#print axioms EndToEnd.threshold_test
#print axioms EndToEnd.self_step
#print axioms EndToEnd.path_identity
#print axioms EndToEnd.path_upper
#print axioms EndToEnd.path_fails
#print axioms EndToEnd.target_le_published
#print axioms EndToEnd.target_le_third
#print axioms EndToEnd.target_strict
#print axioms EndToEnd.published_lt_half
#print axioms EndToEnd.infimum_targets
#print axioms EndToEnd.mass_pos
#print axioms EndToEnd.prefix_budget
#print axioms EndToEnd.reached_pass
#print axioms EndToEnd.earlier_failed
#print axioms EndToEnd.output_upper
#print axioms EndToEnd.avg_push
#print axioms EndToEnd.zeroSum_exists
#print axioms EndToEnd.saddle_exists
#print axioms EndToEnd.restricted_exists
#print axioms EndToEnd.restricted_test
#print axioms EndToEnd.output_exists
#print axioms EndToEnd.card_action
#print axioms EndToEnd.guard_normalized
#print axioms EndToEnd.guard_rational
#print axioms EndToEnd.weights_congr
#print axioms EndToEnd.state_zero
#print axioms EndToEnd.state_step
#print axioms EndToEnd.continuous_weights
#print axioms EndToEnd.zero_direction
#print axioms EndToEnd.avg_scaled
#print axioms EndToEnd.avg_scaled_right
#print axioms EndToEnd.ideal_rows
#print axioms EndToEnd.ideal_future_col
#print axioms EndToEnd.ideal_self
#print axioms EndToEnd.choose_handicaps
#print axioms EndToEnd.ideal_cell
#print axioms EndToEnd.continuous_guard_entry
#print axioms EndToEnd.stable_neighborhood
#print axioms EndToEnd.guard_parameters
#print axioms EndToEnd.point_apply
#print axioms EndToEnd.pure_of_mass_one
#print axioms EndToEnd.guard_saddle
#print axioms EndToEnd.guard_initial_unique
#print axioms EndToEnd.state_row
#print axioms EndToEnd.state_pay
#print axioms EndToEnd.stable_fails
#print axioms EndToEnd.stable_window
#print axioms EndToEnd.pair_decomposition
#print axioms EndToEnd.pair_repair
#print axioms EndToEnd.defeats_returns
#print axioms EndToEnd.finite_obstruction
#print axioms EndToEnd.two_normalized
#print axioms EndToEnd.two_cert
#print axioms EndToEnd.two_unique
#print axioms EndToEnd.two_regret
#print axioms EndToEnd.prefix_rational
#print axioms EndToEnd.threshold_attained
#print axioms EndToEnd.first_exit_attains
#print axioms EndToEnd.relabel_row
#print axioms EndToEnd.relabel_col
#print axioms EndToEnd.relabel_saddle
#print axioms EndToEnd.relabel_best
#print axioms EndToEnd.relabel_regret
#print axioms EndToEnd.relabel_B
#print axioms EndToEnd.relabel_support
#print axioms EndToEnd.relabel_win
#print axioms EndToEnd.relabel_feasible
#print axioms EndToEnd.relabel_reach
#print axioms EndToEnd.relabel_defeats
#print axioms EndToEnd.finite_schedule_lower
#print axioms EndToEnd.guarantees_iff
#print axioms EndToEnd.smallest_target
#print axioms EndToEnd.worst_case
#print axioms EndToEnd.product_query
#print axioms EndToEnd.squareMass_cons
#print axioms EndToEnd.iterated_budget
#print axioms EndToEnd.ideal_weights
#print axioms EndToEnd.ideal_regret
#print axioms EndToEnd.prefix_regrets_tendsto
#print axioms EndToEnd.saddle_optimal
#print axioms EndToEnd.limiting_guarantee
