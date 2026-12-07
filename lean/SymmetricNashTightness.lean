import Mathlib

/-! Scalar certificates for the repair LP. The two mass arguments of the
budget are the initial mass and the sum of the squared repair masses. -/
namespace SymmetricNashTightness

noncomputable section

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

/-- Pad a strategy on at most five actions by zeros. -/
theorem five_regret (p : Fin 5 → ℝ) (hmass : ∑ i, p i = 1) :
    (3:ℝ)/5 ≤ 1-(1-∑ i, (p i)^2)/2 := by
  have hs := Finset.sum_nonneg (s := Finset.univ)
    (fun (i : Fin 5) _ => sq_nonneg (p i-1/5))
  simp [Fin.sum_univ_succ] at hs hmass ⊢
  nlinarith

theorem five_attainment :
    (1:ℝ)-(1-5*(1/5:ℝ)^2)/2 = 3/5 ∧ (1:ℝ)-2/5 = 3/5 := by
  norm_num

#print axioms barrier_square
#print axioms barrier_range
#print axioms budget_step
#print axioms square_completion
#print axioms budget_optimum
#print axioms budget_attainment
#print axioms limiting_ratio
#print axioms den_pos
#print axioms prefix_test
#print axioms prefix_strict
#print axioms threshold_strict
#print axioms threshold_test
#print axioms self_step
#print axioms path_identity
#print axioms path_upper
#print axioms path_fails
#print axioms five_regret
#print axioms five_attainment

end
end SymmetricNashTightness
