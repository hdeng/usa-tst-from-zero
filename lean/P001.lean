import Mathlib

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Dot product of the vectors `AB` and `CD`. -/
def dot (A B C D : Pt) : ℝ := (B 0 - A 0) * (D 0 - C 0) + (B 1 - A 1) * (D 1 - C 1)

/-- Cross product of the vectors `AB` and `CD`. -/
def cr (A B C D : Pt) : ℝ := (B 0 - A 0) * (D 1 - C 1) - (B 1 - A 1) * (D 0 - C 0)

/-- `P` lies on line `AB` (for `A ≠ B`). -/
def OnLine (P A B : Pt) : Prop := cr A B A P = 0

/-- `AB ⟂ CD`. -/
def Perp (A B C D : Pt) : Prop := dot A B C D = 0

/-- `AB ∥ CD` (possibly the same line). -/
def Para (A B C D : Pt) : Prop := cr A B C D = 0

/-- `F` is the foot of the perpendicular from `P` to line `AB`. -/
def Foot (F P A B : Pt) : Prop := OnLine F A B ∧ Perp P F A B

lemma dist_sq (A B : Pt) : dist A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma dist_eq_iff (A B C D : Pt) : dist A B = dist C D ↔
    (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 := by
  rw [← dist_sq, ← dist_sq]
  exact ⟨fun h => by rw [h], fun h => by
    have := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp h)
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at this⟩

lemma pt_ext {P Q : Pt} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i; fin_cases i <;> assumption

lemma pt_eq (P : Pt) : ∃ x y : ℝ, P = !₂[x, y] := ⟨P 0, P 1, pt_ext rfl rfl⟩

/-- `T` is a similarity of the plane with squared ratio `k`; it preserves orientation. -/
structure Sim (T : Pt → Pt) (k : ℝ) : Prop where
  pos : 0 < k
  dot : ∀ P Q R S, dot (T P) (T Q) (T R) (T S) = k * dot P Q R S
  cr : ∀ P Q R S, cr (T P) (T Q) (T R) (T S) = k * cr P Q R S
  dist : ∀ P Q R S, dist (T P) (T Q) = dist (T R) (T S) ↔ dist P Q = dist R S
  inj : ∀ P Q, T P = T Q ↔ P = Q
  sur : ∀ P, ∃ Q, T Q = P

namespace Sim
variable {T : Pt → Pt} {k : ℝ} (h : Sim T k)
include h
lemma perp (A B C D : Pt) : Perp (T A) (T B) (T C) (T D) ↔ Perp A B C D := by
  simp [Perp, h.dot, h.pos.ne']
lemma para (A B C D : Pt) : Para (T A) (T B) (T C) (T D) ↔ Para A B C D := by
  simp [Para, h.cr, h.pos.ne']
lemma onLine (A B C : Pt) : OnLine (T A) (T B) (T C) ↔ OnLine A B C := by
  simp [OnLine, h.cr, h.pos.ne']
lemma foot (A B C D : Pt) : Foot (T A) (T B) (T C) (T D) ↔ Foot A B C D := by
  simp [Foot, h.perp, h.onLine]
lemma dot_pos (A B C D : Pt) : 0 < _root_.dot (T A) (T B) (T C) (T D) ↔ 0 < _root_.dot A B C D := by
  rw [h.dot, mul_pos_iff_of_pos_left h.pos]
lemma cr_pos (A B C D : Pt) : 0 < _root_.cr (T A) (T B) (T C) (T D) ↔ 0 < _root_.cr A B C D := by
  rw [h.cr, mul_pos_iff_of_pos_left h.pos]
lemma cr_ne (A B C D : Pt) : _root_.cr (T A) (T B) (T C) (T D) ≠ 0 ↔ _root_.cr A B C D ≠ 0 := by
  simp [h.cr, h.pos.ne']
lemma opp (A B C D E F G H : Pt) : _root_.cr (T A) (T B) (T C) (T D) * _root_.cr (T E) (T F) (T G) (T H) < 0 ↔
    _root_.cr A B C D * _root_.cr E F G H < 0 := by
  have hk := h.pos
  have : 0 < k * k := by positivity
  rw [h.cr, h.cr, show ∀ x y, k * x * (k * y) = (k * k) * (x * y) by intros; ring]
  constructor
  · intro H; by_contra h2; push Not at h2; nlinarith [mul_nonneg this.le h2]
  · intro H; exact mul_neg_of_pos_of_neg this H
end Sim

/-- A similarity that sends `A` to `(0,0)` and `B` to `(1,0)`. -/
lemma frame (A B : Pt) (h : A ≠ B) : ∃ (T : Pt → Pt) (k : ℝ), Sim T k ∧ T A = !₂[0, 0] ∧ T B = !₂[1, 0] := by
  have hn : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    rcases eq_or_ne (B 0) (A 0) with h0 | h0
    · have h1 : B 1 - A 1 ≠ 0 := fun h1 => h (pt_ext h0.symm (by linarith))
      positivity
    · have h1 : B 0 - A 0 ≠ 0 := sub_ne_zero.mpr h0
      positivity
  set n := (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 with hnd
  have hd : ∀ P Q R S : Pt, (dot A B A P / n - dot A B A Q / n) * (dot A B A R / n - dot A B A S / n)
      + (cr A B A P / n - cr A B A Q / n) * (cr A B A R / n - cr A B A S / n)
      = 1 / n * ((P 0 - Q 0) * (R 0 - S 0) + (P 1 - Q 1) * (R 1 - S 1)) := by
    intro P Q R S
    field_simp
    simp only [dot, cr, hnd]; ring
  have hc : ∀ P Q R S : Pt, (dot A B A P / n - dot A B A Q / n) * (cr A B A R / n - cr A B A S / n)
      - (cr A B A P / n - cr A B A Q / n) * (dot A B A R / n - dot A B A S / n)
      = 1 / n * ((P 0 - Q 0) * (R 1 - S 1) - (P 1 - Q 1) * (R 0 - S 0)) := by
    intro P Q R S
    field_simp
    simp only [dot, cr, hnd]; ring
  have hi : ∀ P Q : Pt, dot A B A P / n = dot A B A Q / n → cr A B A P / n = cr A B A Q / n → P = Q := by
    intro P Q h1 h2
    have := hd P Q P Q
    rw [h1, h2] at this
    have h3 : (P 0 - Q 0) * (P 0 - Q 0) + (P 1 - Q 1) * (P 1 - Q 1) = 0 := by
      have h4 : 1 / n ≠ 0 := by positivity
      apply mul_left_cancel₀ h4
      rw [← this]; ring
    apply pt_ext <;> nlinarith [mul_self_nonneg (P 0 - Q 0), mul_self_nonneg (P 1 - Q 1)]
  refine ⟨fun P => !₂[dot A B A P / n, cr A B A P / n], 1 / n, ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro P Q R S
    have := hd Q P S R
    simpa [dot] using this
  · intro P Q R S
    have := hc Q P S R
    simpa [cr] using this
  · intro P Q R S
    rw [dist_eq_iff, dist_eq_iff]
    have h1 := hd P Q P Q
    have h2 := hd R S R S
    have h4 : 1 / n ≠ 0 := by positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h
      apply mul_left_cancel₀ h4
      linear_combination h - h1 + h2
    · intro h
      linear_combination h1 - h2 + 1 / n * h
  · intro P Q
    constructor
    · intro h
      exact hi P Q (by simpa using congrFun (congrArg WithLp.ofLp h) 0) (by simpa using congrFun (congrArg WithLp.ofLp h) 1)
    · rintro rfl; rfl
  · intro P
    refine ⟨!₂[A 0 + (B 0 - A 0) * P 0 - (B 1 - A 1) * P 1, A 1 + (B 1 - A 1) * P 0 + (B 0 - A 0) * P 1], ?_⟩
    apply pt_ext <;> simp only [dot, cr, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      field_simp <;> rw [hnd] <;> ring
  · simp [dot, cr]
  · apply pt_ext
    · simp only [dot, Matrix.cons_val_zero]
      rw [div_eq_one_iff_eq hn.ne', hnd]; ring
    · simp [cr]; left; ring

lemma inner_eq_dot (A B C D : Pt) : inner ℝ (B -ᵥ A) (D -ᵥ C) = dot A B C D := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma sq_add_sq_id (A B C D : Pt) :
    dot A B C D ^ 2 + cr A B C D ^ 2 = (dist A B * dist C D) ^ 2 := by
  rw [mul_pow, dist_sq, dist_sq]; simp only [dot, cr]; ring

lemma cos_ang (A B C : Pt) : Real.cos (∠ A B C) = dot B A B C / (dist B A * dist B C) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, inner_eq_dot, dist_comm B A, dist_comm B C,
    dist_eq_norm_vsub, dist_eq_norm_vsub]

lemma sin_ang (A B C : Pt) (h1 : A ≠ B) (h2 : C ≠ B) :
    Real.sin (∠ A B C) = |cr B A B C| / (dist B A * dist B C) := by
  have h : 0 < dist B A * dist B C := mul_pos (dist_pos.2 h1.symm) (dist_pos.2 h2.symm)
  have h3 : 0 ≤ Real.sin (∠ A B C) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg ..) (EuclideanGeometry.angle_le_pi ..)
  have h4 := Real.sin_sq_add_cos_sq (∠ A B C)
  have h5 := sq_add_sq_id B A B C
  rw [cos_ang] at h4
  have : Real.sin (∠ A B C) ^ 2 = (cr B A B C / (dist B A * dist B C)) ^ 2 := by
    have h6 : (dist B A * dist B C) ≠ 0 := by rintro h'; simp [h'] at h
    have h8 : (dot B A B C / (dist B A * dist B C)) ^ 2 * (dist B A * dist B C) ^ 2 = dot B A B C ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h6)]
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h6)]
    linear_combination (dist B A * dist B C) ^ 2 * h4 - h8 - h5
  have h7 := sq_eq_sq_iff_abs_eq_abs _ _ |>.1 this
  rw [abs_of_nonneg h3, abs_div, abs_of_pos h] at h7
  exact h7

/-- acute angle means positive dot product -/
lemma ang_acute (A B C : Pt) : ∠ A B C < Real.pi / 2 ↔ 0 < dot B A B C := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.arccos_lt_pi_div_two, inner_eq_dot]
  constructor
  · intro h
    rcases div_pos_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 (by positivity))
  · intro h
    have h1 : A ≠ B := by rintro rfl; simp [dot] at h
    have h2 : C ≠ B := by rintro rfl; simp [dot] at h
    have h3 : 0 < ‖A -ᵥ B‖ := norm_pos_iff.2 (vsub_ne_zero.2 h1)
    have h4 : 0 < ‖C -ᵥ B‖ := norm_pos_iff.2 (vsub_ne_zero.2 h2)
    positivity

lemma ne_of_cr {A B C D : Pt} (h : cr A B C D ≠ 0) : B ≠ A ∧ D ≠ C := by
  constructor <;> rintro rfl <;> simp [cr] at h

/-- Equal angles, both different from `0` and `π`, compared through cotangents. -/
lemma ang_eq (A B C D E F : Pt) (h1 : cr B A B C ≠ 0) (h2 : cr E D E F ≠ 0) :
    ∠ A B C = ∠ D E F ↔ dot B A B C * |cr E D E F| = dot E D E F * |cr B A B C| := by
  obtain ⟨a1, a2⟩ := ne_of_cr h1
  obtain ⟨a3, a4⟩ := ne_of_cr h2
  have n1 : 0 < dist B A * dist B C := mul_pos (dist_pos.2 a1.symm) (dist_pos.2 a2.symm)
  have n2 : 0 < dist E D * dist E F := mul_pos (dist_pos.2 a3.symm) (dist_pos.2 a4.symm)
  have s1 := sin_ang A B C a1 a2
  have s2 := sin_ang D E F a3 a4
  have c1 := cos_ang A B C
  have c2 := cos_ang D E F
  set n := dist B A * dist B C
  set m := dist E D * dist E F
  rw [eq_div_iff n1.ne'] at s1 c1
  rw [eq_div_iff n2.ne'] at s2 c2
  have p1 : 0 < |cr B A B C| := abs_pos.2 h1
  have p2 : 0 < |cr E D E F| := abs_pos.2 h2
  rw [← s1, ← s2, ← c1, ← c2] at *
  constructor
  · intro h; rw [h]; ring
  · intro h
    have h3 : Real.sin (∠ D E F - ∠ A B C) = 0 := by
      rw [Real.sin_sub]
      have : n * m ≠ 0 := (mul_pos n1 n2).ne'
      apply mul_left_cancel₀ this
      linear_combination h
    have b1 := EuclideanGeometry.angle_nonneg A B C
    have b2 := EuclideanGeometry.angle_le_pi A B C
    have b3 := EuclideanGeometry.angle_nonneg D E F
    have b4 := EuclideanGeometry.angle_le_pi D E F
    have t1 : 0 < Real.sin (∠ A B C) := pos_of_mul_pos_left p1 n1.le
    have t2 : 0 < Real.sin (∠ D E F) := pos_of_mul_pos_left p2 n2.le
    have b5 : ∠ A B C ≠ Real.pi := fun h => by rw [h] at t1; simp at t1
    have b6 : ∠ D E F ≠ Real.pi := fun h => by rw [h] at t2; simp at t2
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (x := ∠ D E F - ∠ A B C)
      (by linarith [lt_of_le_of_ne b2 b5]) (by linarith [lt_of_le_of_ne b4 b6])).1 h3
    linarith

lemma ang_def (A B C : Pt) : ∠ A B C = Real.arccos (dot B A B C / (dist B A * dist B C)) := by
  rw [← cos_ang, Real.arccos_cos (EuclideanGeometry.angle_nonneg ..) (EuclideanGeometry.angle_le_pi ..)]

lemma not_col {A B C : Pt} (h : cr A B A C ≠ 0) : ¬Collinear ℝ ({A, B, C} : Set Pt) := by
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 hc
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨s, hs⟩ := hv C (by simp)
  apply h
  rw [hr, hs]; simp [cr]; ring

lemma col_of {A B C : Pt} (h : cr A B A C = 0) : Collinear ℝ ({A, B, C} : Set Pt) := by
  rcases eq_or_ne A B with rfl | hne
  · simpa using collinear_pair ℝ A C
  rw [collinear_iff_of_mem (p₀ := A) (by simp)]
  refine ⟨B - A, ?_⟩
  have hn : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
    intro h'
    exact hne.symm (pt_ext (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)])
      (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]))
  simp only [cr] at h
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨((P 0 - A 0) * (B 0 - A 0) + (P 1 - A 1) * (B 1 - A 1)) / ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), ?_⟩
    apply pt_ext
    · simp; field_simp; linear_combination (-(B 1 - A 1)) * h
    · simp; field_simp; linear_combination (B 0 - A 0) * h

lemma col_iff (A B C : Pt) : Collinear ℝ ({A, B, C} : Set Pt) ↔ cr A B A C = 0 :=
  ⟨fun h => by by_contra h'; exact not_col h' h, col_of⟩

lemma dist_lt_iff (A B C D : Pt) : dist A B < dist C D ↔
    (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 < (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 := by
  rw [← dist_sq, ← dist_sq, sq_lt_sq, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]

/-- In a triangle the larger angle is opposite the larger side. -/
lemma ang_lt (A B C : Pt) (h : cr A B A C ≠ 0) : ∠ A B C < ∠ B A C ↔ dist A C < dist B C := by
  have h1 : cr C A C B ≠ 0 := by rwa [show cr C A C B = cr A B A C by simp only [cr]; ring]
  have := angle_lt_iff_dist_lt (not_col h1)
  rw [dist_comm A C, dist_comm B C, EuclideanGeometry.angle_comm A B C]
  rw [EuclideanGeometry.angle_comm B A C] at *
  exact this

lemma mem_seg (P A B : Pt) : P ∈ segment ℝ A B ↔ cr P A P B = 0 ∧ dot P A P B ≤ 0 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨by simp [cr]; ring, ?_⟩
    have : dot (A + t • (B - A)) A (A + t • (B - A)) B
      = -(t * (1 - t) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)) := by simp [dot]; ring
    rw [this]
    have : 0 ≤ 1 - t := by linarith
    have : 0 ≤ t * (1 - t) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by positivity
    linarith
  · rintro ⟨h1, h2⟩
    simp only [cr, dot] at h1 h2
    rcases eq_or_ne A B with rfl | hne
    · refine ⟨0, by simp, ?_⟩
      apply pt_ext <;> simp <;> nlinarith [sq_nonneg (A 0 - P 0), sq_nonneg (A 1 - P 1)]
    have hn : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      by_contra h
      exact hne (pt_ext (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)])
        (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]))
    set n := (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 with hnd
    set d := (B 0 - A 0) * (P 0 - A 0) + (B 1 - A 1) * (P 1 - A 1) with hd
    have e0 : n * (P 0 - A 0) = d * (B 0 - A 0) := by rw [hnd, hd]; linear_combination (-(B 1 - A 1)) * h1
    have e1 : n * (P 1 - A 1) = d * (B 1 - A 1) := by rw [hnd, hd]; linear_combination (B 0 - A 0) * h1
    have h3 : 0 ≤ d * (n - d) := by
      have : d * (n - d) = -(n * ((A 0 - P 0) * (B 0 - P 0) + (A 1 - P 1) * (B 1 - P 1))) := by
        rw [hnd, hd]; linear_combination ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) * h1
      rw [this]; nlinarith
    have h4 : 0 ≤ d := by by_contra h; nlinarith
    have h5 : d ≤ n := by by_contra h; nlinarith
    refine ⟨d / n, ⟨by positivity, by rw [div_le_one hn]; exact h5⟩, ?_⟩
    apply pt_ext <;> simp <;> field_simp <;> linarith

lemma seg_param {P A B : Pt} (h : P ∈ segment ℝ A B) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    P = !₂[A 0 + t * (B 0 - A 0), A 1 + t * (B 1 - A 1)] := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, pt_ext (by simp) (by simp)⟩

lemma cr_perm (A B C : Pt) : cr B C B A = cr A B A C ∧ cr C A C B = cr A B A C ∧ cr B A B C = -cr A B A C := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cr] <;> ring

namespace Sim
variable {T : Pt → Pt} {k : ℝ} (h : Sim T k)
include h
lemma seg (P A B : Pt) : T P ∈ segment ℝ (T A) (T B) ↔ P ∈ segment ℝ A B := by
  rw [mem_seg, mem_seg, h.cr, h.dot]
  have := h.pos
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [this.ne'] using h1, by by_contra h3; push Not at h3; nlinarith [mul_pos this h3]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1]; ring, by nlinarith⟩
lemma dist_eq (A B : Pt) : Dist.dist (T A) (T B) = √k * Dist.dist A B := by
  have h1 : Dist.dist (T A) (T B) ^ 2 = (√k * Dist.dist A B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h.pos.le, dist_sq, dist_sq]
    have := h.dot A B A B
    simp only [_root_.dot] at this
    linear_combination this
  have h2 := sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h1
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg k) dist_nonneg)] at h2
lemma ang (A B C : Pt) : ∠ (T A) (T B) (T C) = ∠ A B C := by
  rw [ang_def, ang_def, h.dot, h.dist_eq, h.dist_eq]
  congr 1
  have h1 : √k * √k = k := Real.mul_self_sqrt h.pos.le
  have h2 := h.pos.ne'
  rw [show √k * Dist.dist B A * (√k * Dist.dist B C) = (√k * √k) * (Dist.dist B A * Dist.dist B C) by ring, h1,
    mul_div_mul_left _ _ h2]
lemma dist_lt (A B C D : Pt) : Dist.dist (T A) (T B) < Dist.dist (T C) (T D) ↔ Dist.dist A B < Dist.dist C D := by
  rw [h.dist_eq, h.dist_eq]
  exact mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 h.pos)
end Sim

/-- Two angles are equal if their dot and (unsigned) cross products are proportional. -/
lemma ang_scale {A B C D E F : Pt} (l : ℝ) (hl : 0 < l) (h1 : A ≠ B) (h2 : C ≠ B)
    (h3 : D ≠ E) (h4 : F ≠ E) (hd : dot B A B C = l * dot E D E F)
    (hc : |cr B A B C| = l * |cr E D E F|) : ∠ A B C = ∠ D E F := by
  have n1 : 0 < dist B A * dist B C := mul_pos (dist_pos.2 h1.symm) (dist_pos.2 h2.symm)
  have n2 : 0 < dist E D * dist E F := mul_pos (dist_pos.2 h3.symm) (dist_pos.2 h4.symm)
  have e : dist B A * dist B C = l * (dist E D * dist E F) := by
    have h : (dist B A * dist B C) ^ 2 = (l * (dist E D * dist E F)) ^ 2 := by
      rw [← sq_add_sq_id, ← sq_abs (cr B A B C), hc, hd, mul_pow l (dist E D * dist E F), ← sq_add_sq_id,
        ← sq_abs (cr E D E F)]
      ring
    exact (sq_eq_sq₀ n1.le (by positivity)).1 h
  rw [ang_def, ang_def, e, hd, mul_div_mul_left _ _ hl.ne']

lemma ne0 {S T : Pt} (h : S 0 ≠ T 0) : S ≠ T := by rintro rfl; exact h rfl
lemma ne1 {S T : Pt} (h : S 1 ≠ T 1) : S ≠ T := by rintro rfl; exact h rfl

lemma Sim.mid {T : Pt → Pt} {k : ℝ} (h : Sim T k) (A B : Pt) : T (midpoint ℝ A B) = midpoint ℝ (T A) (T B) := by
  have a1 : Dist.dist (T A) (T (midpoint ℝ A B)) = Dist.dist (T (midpoint ℝ A B)) (T B) := by
    rw [h.dist, dist_left_midpoint, dist_midpoint_right]
  have a2 : Dist.dist (T A) (T (midpoint ℝ A B)) = Dist.dist (T A) (T B) / 2 := by
    rw [h.dist_eq, h.dist_eq, dist_left_midpoint, Real.norm_ofNat]; ring
  exact eq_midpoint_of_dist_eq_half a2 (by rw [← a1, a2])

/-- `ABCD` is a convex quadrilateral with vertices in this order (either orientation). -/
def Convex4 (A B C D : Pt) : Prop :=
  (0 < cr A B B C ∧ 0 < cr B C C D ∧ 0 < cr C D D A ∧ 0 < cr D A A B) ∨
  (cr A B B C < 0 ∧ cr B C C D < 0 ∧ cr C D D A < 0 ∧ cr D A A B < 0)

lemma Convex4.ne {A B C D : Pt} (h : Convex4 A B C D) :
    cr A B B C ≠ 0 ∧ cr B C C D ≠ 0 ∧ cr C D D A ≠ 0 ∧ cr D A A B ≠ 0 := by
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact ⟨a.ne', b.ne', c.ne', d.ne'⟩
  · exact ⟨a.ne, b.ne, c.ne, d.ne⟩

lemma Sim.convex4 {T : Pt → Pt} {k : ℝ} (h : Sim T k) (A B C D : Pt) :
    Convex4 (T A) (T B) (T C) (T D) ↔ Convex4 A B C D := by
  have hp := h.pos
  have e : ∀ x, k * x < 0 ↔ x < 0 := fun x =>
    ⟨fun h => by by_contra h2; push Not at h2; exact absurd h (not_lt.2 (mul_nonneg hp.le h2)),
      fun h => mul_neg_of_pos_of_neg hp h⟩
  simp only [Convex4, h.cr, mul_pos_iff_of_pos_left hp, e]

/-- `P` is strictly inside triangle `ABC`: on the same side of each side line as the third vertex. -/
def Inside (P A B C : Pt) : Prop :=
  0 < cr A B A P * cr A B A C ∧ 0 < cr B C B P * cr B C B A ∧ 0 < cr C A C P * cr C A C B

/-- `I` is the incenter of `ABC`, and `D`, `E`, `F` are the points where the incircle touches `BC`, `CA`, `AB`:
`I` is inside, `D`, `E`, `F` are its feet on the sides, and `ID = IE = IF`. -/
def Incircle (I D E F A B C : Pt) : Prop :=
  Inside I A B C ∧ Foot D I B C ∧ Foot E I C A ∧ Foot F I A B ∧ dist I D = dist I E ∧ dist I E = dist I F

/-- Distance from a point to a line. -/
lemma foot_dist {F P A B : Pt} (hne : A ≠ B) (h : Foot F P A B) : dist P F = |cr A B A P| / dist A B := by
  obtain ⟨h1, h2⟩ := h
  have hp : 0 < dist A B := dist_pos.2 hne
  rw [eq_div_iff hp.ne', ← abs_of_nonneg (mul_nonneg dist_nonneg dist_nonneg : 0 ≤ dist P F * dist A B),
    ← sq_eq_sq_iff_abs_eq_abs, mul_pow, dist_sq, dist_sq]
  simp only [OnLine, Perp, cr, dot] at *
  obtain ⟨u0, hu0⟩ : ∃ t, t = B 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ t, t = B 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ t, t = P 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ t, t = P 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ t, t = F 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ t, t = F 1 - A 1 := ⟨_, rfl⟩
  have h1 : u0*f1-u1*f0 = 0 := by subst hu0 hu1 hf0 hf1; linear_combination h1
  have h2 : (f0-p0)*u0+(f1-p1)*u1 = 0 := by subst hu0 hu1 hf0 hf1 hp0 hp1; linear_combination h2
  have h3 : (u0^2+u1^2)*((p0-f0)^2+(p1-f1)^2)-(u0*p1-u1*p0)^2 = 0 := by
    linear_combination (f1*u0 - f0*u1 + 2*u1*p0 - 2*u0*p1)*h1 + (f0*u0 + f1*u1 - u0*p0 - u1*p1)*h2
  subst hu0 hu1 hf0 hf1 hp0 hp1
  linear_combination h3

lemma Sim.inside {T : Pt → Pt} {k : ℝ} (h : Sim T k) (P A B C : Pt) :
    Inside (T P) (T A) (T B) (T C) ↔ Inside P A B C := by
  have hk : 0 < k * k := mul_pos h.pos h.pos
  have e : ∀ x y, 0 < k * x * (k * y) ↔ 0 < x * y := fun x y => by
    rw [show k * x * (k * y) = (k * k) * (x * y) by ring, mul_pos_iff_of_pos_left hk]
  simp only [Inside, h.cr, e]

lemma Sim.incircle {T : Pt → Pt} {k : ℝ} (h : Sim T k) (I D E F A B C : Pt) :
    Incircle (T I) (T D) (T E) (T F) (T A) (T B) (T C) ↔ Incircle I D E F A B C := by
  simp only [Incircle, h.inside, h.foot, h.dist]

/-- Coordinates of a triangle in terms of its incenter `(v, r)` when `A = (0,0)`, `B = (1,0)`. -/
lemma inc_frame {A B C I D E F : Pt} (eA : A = !₂[0, 0]) (eB : B = !₂[1, 0]) (h : Incircle I D E F A B C) :
    ∃ v r : ℝ, 0 < v ∧ v < 1 ∧ r ≠ 0 ∧ 0 < v * (1 - v) - r ^ 2 ∧ I = !₂[v, r] ∧ F = !₂[v, 0] ∧
      C = !₂[(v ^ 2 - r ^ 2) * (1 - v) / (v * (1 - v) - r ^ 2), 2 * r * v * (1 - v) / (v * (1 - v) - r ^ 2)] ∧
      E = !₂[v * (v ^ 2 - r ^ 2) / (v ^ 2 + r ^ 2), 2 * v ^ 2 * r / (v ^ 2 + r ^ 2)] ∧
      D = !₂[1 - (1 - v) * ((1 - v) ^ 2 - r ^ 2) / ((1 - v) ^ 2 + r ^ 2),
        2 * (1 - v) ^ 2 * r / ((1 - v) ^ 2 + r ^ 2)] := by
  obtain ⟨⟨i1, i2, i3⟩, hD, hE, hF, d1, d2⟩ := h
  have ca : C ≠ A := by rintro rfl; simp [cr] at i3
  have bc : B ≠ C := by rintro rfl; simp [cr] at i2
  have ab : A ≠ B := by rintro rfl; simp [cr] at i1
  rw [foot_dist bc hD, foot_dist ca hE] at d1
  rw [foot_dist ca hE, foot_dist ab hF] at d2
  obtain ⟨p, q, rfl⟩ := pt_eq C
  obtain ⟨v, r, rfl⟩ := pt_eq I
  obtain ⟨d0, d1', rfl⟩ := pt_eq D
  obtain ⟨e0, e1, rfl⟩ := pt_eq E
  obtain ⟨f0, f1, rfl⟩ := pt_eq F
  have lab : dist A B = 1 := by
    have := dist_sq A B
    rw [eA, eB] at this ⊢; simp at this
    rcases this with h | h
    · exact h
    · linarith [dist_nonneg (x := (!₂[0, 0] : Pt)) (y := !₂[1, 0])]
  have l1 := dist_sq B !₂[p, q]
  have l2 := dist_sq !₂[p, q] A
  have n1 := (dist_pos.2 bc).ne'
  have n2 := (dist_pos.2 ca).ne'
  rw [lab, div_one] at d2
  rw [d2] at d1
  rw [div_eq_iff n1] at d1
  rw [div_eq_iff n2] at d2
  have d1 := congrArg (· ^ 2) d1
  have d2 := congrArg (· ^ 2) d2
  simp only [mul_pow, sq_abs, l1, l2] at d1 d2
  subst eA eB
  simp [cr, Foot, OnLine, Perp, dot] at i1 i2 i3 hD hE hF d1 d2
  obtain ⟨rfl, hF⟩ := hF
  obtain rfl : f0 = v := by linarith
  have q0 : q ≠ 0 := by rintro rfl; simp at i1
  have r0 : r ≠ 0 := by rintro rfl; simp at i1
  have e1' : q * (f0 ^ 2 - r ^ 2) - 2 * p * r * f0 = 0 := by
    apply mul_left_cancel₀ q0; linear_combination d2
  have e2' : q * ((1 - f0) ^ 2 - r ^ 2) - 2 * (1 - p) * r * (1 - f0) = 0 := by
    apply mul_left_cancel₀ q0; linear_combination d1
  have v0 : f0 ≠ 0 := by
    rintro rfl; apply mul_ne_zero q0 (pow_ne_zero 2 r0); linear_combination (-1) * e1'
  have v1 : 1 - f0 ≠ 0 := by
    intro h; rw [h] at e2'; apply mul_ne_zero q0 (pow_ne_zero 2 r0); linear_combination (-1) * e2'
  obtain ⟨M, hM⟩ : ∃ M, M = f0 * (1 - f0) - r ^ 2 := ⟨_, rfl⟩
  have qM : q * M = 2 * r * f0 * (1 - f0) := by rw [hM]; linear_combination (1 - f0) * e1' + f0 * e2'
  have M0 : M ≠ 0 := by
    rintro h; rw [h] at qM
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero r0) v0) v1 (by linarith)
  have pM : p * M = (f0 ^ 2 - r ^ 2) * (1 - f0) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero r0) v0)
    linear_combination (f0 ^ 2 - r ^ 2) * qM - M * e1'
  have M2 : 0 < M ^ 2 := by positivity
  have v0' : 0 < f0 := by
    have h1 := mul_pos M2 i3
    have h2 : 0 < 2 * r ^ 2 * (1 - f0) ^ 2 * (f0 ^ 2 + r ^ 2) := by positivity
    have h3 : M ^ 2 * ((-(p * (r - q)) + q * (f0 - p)) * (p * q + q * (1 - p)))
      = 2 * r ^ 2 * (1 - f0) ^ 2 * (f0 ^ 2 + r ^ 2) * f0 := by
      have : M ^ 2 * ((-(p * (r - q)) + q * (f0 - p)) * (p * q + q * (1 - p)))
        = (q * M) * (f0 * (q * M) - r * (p * M)) := by ring
      rw [this, qM, pM]; ring
    rw [h3] at h1
    exact pos_of_mul_pos_right h1 h2.le
  have v1' : 0 < 1 - f0 := by
    have h1 := mul_pos M2 i2
    have h2 : 0 < 2 * r ^ 2 * f0 ^ 2 * ((1 - f0) ^ 2 + r ^ 2) := by positivity
    have h3 : M ^ 2 * (((p - 1) * r - q * (f0 - 1)) * q)
      = 2 * r ^ 2 * f0 ^ 2 * ((1 - f0) ^ 2 + r ^ 2) * (1 - f0) := by
      have : M ^ 2 * (((p - 1) * r - q * (f0 - 1)) * q)
        = (q * M) * ((1 - f0) * (q * M) + r * (p * M) - r * M) := by ring
      rw [this, qM, pM, hM]; ring
    rw [h3] at h1
    exact pos_of_mul_pos_right h1 h2.le
  have M0' : 0 < M := by
    have h1 := mul_pos M2 i1
    have h2 : 0 < 2 * r ^ 2 * f0 * (1 - f0) := by positivity
    have h3 : M ^ 2 * (r * q) = 2 * r ^ 2 * f0 * (1 - f0) * M := by
      have : M ^ 2 * (r * q) = r * M * (q * M) := by ring
      rw [this, qM]; ring
    rw [h3] at h1
    exact pos_of_mul_pos_right h1 h2.le
  have hq : q = 2 * r * f0 * (1 - f0) / M := by rw [eq_div_iff M0]; exact qM
  have hp : p = (f0 ^ 2 - r ^ 2) * (1 - f0) / M := by rw [eq_div_iff M0]; exact pM
  have s1 : 0 < f0 ^ 2 + r ^ 2 := by positivity
  have s2 : 0 < (1 - f0) ^ 2 + r ^ 2 := by positivity
  have b0 := v1'.ne'
  obtain ⟨E1, E2⟩ := hE
  obtain ⟨D1, D2⟩ := hD
  have x1 : (f0 ^ 2 - r ^ 2) * e1 - 2 * r * f0 * e0 = 0 := by
    apply mul_left_cancel₀ b0
    linear_combination (-M) * E1 - e1 * pM + e0 * qM
  have x2 : (f0 ^ 2 - r ^ 2) * e0 + 2 * r * f0 * e1 - f0 * (f0 ^ 2 + r ^ 2) = 0 := by
    apply mul_left_cancel₀ b0
    linear_combination (-M) * E2 - (e0 - f0) * pM - (e1 - r) * qM
  have p1M : (1 - p) * M = ((1 - f0) ^ 2 - r ^ 2) * f0 := by rw [sub_mul, pM, hM]; ring
  have y1 : ((1 - f0) ^ 2 - r ^ 2) * d1' - 2 * r * (1 - f0) * (1 - d0) = 0 := by
    apply mul_left_cancel₀ v0
    linear_combination (-M) * D1 - d1' * p1M + (1 - d0) * qM
  have y2 : ((1 - f0) ^ 2 - r ^ 2) * (1 - d0) + 2 * r * (1 - f0) * d1' - (1 - f0) * ((1 - f0) ^ 2 + r ^ 2) = 0 := by
    apply mul_left_cancel₀ v0
    linear_combination M * D2 - (f0 - d0) * p1M - (d1' - r) * qM
  have E0 : e0 = f0 * (f0 ^ 2 - r ^ 2) / (f0 ^ 2 + r ^ 2) := by
    rw [eq_div_iff s1.ne']; apply mul_left_cancel₀ s1.ne'
    linear_combination (f0 ^ 2 - r ^ 2) * x2 - 2 * r * f0 * x1
  have E1' : e1 = 2 * f0 ^ 2 * r / (f0 ^ 2 + r ^ 2) := by
    rw [eq_div_iff s1.ne']; apply mul_left_cancel₀ s1.ne'
    linear_combination (f0 ^ 2 - r ^ 2) * x1 + 2 * r * f0 * x2
  have D0 : d0 = 1 - (1 - f0) * ((1 - f0) ^ 2 - r ^ 2) / ((1 - f0) ^ 2 + r ^ 2) := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff s2.ne']; apply mul_left_cancel₀ s2.ne'
    linear_combination (-((1 - f0) ^ 2 - r ^ 2)) * y2 + 2 * r * (1 - f0) * y1
  have D1'' : d1' = 2 * (1 - f0) ^ 2 * r / ((1 - f0) ^ 2 + r ^ 2) := by
    rw [eq_div_iff s2.ne']; apply mul_left_cancel₀ s2.ne'
    linear_combination ((1 - f0) ^ 2 - r ^ 2) * y1 + 2 * r * (1 - f0) * y2
  rw [hM] at hp hq M0'
  exact ⟨f0, r, v0', by linarith, r0, M0', rfl, rfl, by rw [hp, hq], by rw [E0, E1'], by rw [D0, D1'']⟩

lemma cr_ne_of_inside {P A B C : Pt} (h : Inside P A B C) : cr A B A C ≠ 0 := fun h' => by
  have := h.1; rw [h'] at this; simp at this

/-- Rename the vertices of the triangle. -/
lemma Incircle.rot {I D E F A B C : Pt} (h : Incircle I D E F A B C) : Incircle I E F D B C A := by
  obtain ⟨⟨a, b, c⟩, hD, hE, hF, h1, h2⟩ := h
  exact ⟨⟨b, c, a⟩, hE, hF, hD, h2, (h1.trans h2).symm⟩

lemma Foot.swap {F P A B : Pt} (h : Foot F P A B) : Foot F P B A := by
  obtain ⟨a, b⟩ := h
  constructor
  · simp only [OnLine, cr] at *; linear_combination (-1) * a
  · simp only [Perp, dot] at *; linear_combination (-1) * b

lemma Incircle.swap {I D E F A B C : Pt} (h : Incircle I D E F A B C) : Incircle I E D F B A C := by
  obtain ⟨⟨a, b, c⟩, hD, hE, hF, h1, h2⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, hE.swap, hD.swap, hF.swap, h1.symm, h1.trans h2⟩
  · convert a using 1; simp only [cr]; ring
  · convert c using 1; simp only [cr]; ring
  · convert b using 1; simp only [cr]; ring

/-- The stretch from `O` with factor `k`. -/
def hom (O : Pt) (k : ℝ) (P : Pt) : Pt := !₂[O 0 + k * (P 0 - O 0), O 1 + k * (P 1 - O 1)]

lemma sim_hom (O : Pt) {k : ℝ} (hk : 0 < k) : Sim (hom O k) (k ^ 2) where
  pos := by positivity
  dot P Q R S := by simp [dot, hom]; ring
  cr P Q R S := by simp [cr, hom]; ring
  dist P Q R S := by
    rw [dist_eq_iff, dist_eq_iff]; simp only [hom, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h; apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne'); linear_combination h
    · intro h; linear_combination k ^ 2 * h
  inj P Q := by
    constructor
    · intro h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      have h1 := congrFun (congrArg WithLp.ofLp h) 1
      simp [hom] at h0 h1
      exact pt_ext (by rcases h0 with h | h; · exact h
                       · exact absurd h hk.ne') (by rcases h1 with h | h; · exact h
                                                    · exact absurd h hk.ne')
    · rintro rfl; rfl
  sur P := ⟨!₂[O 0 + (P 0 - O 0) / k, O 1 + (P 1 - O 1) / k], pt_ext (by simp [hom]; field_simp; ring) (by simp [hom]; field_simp; ring)⟩

/-- A triangle has only one incircle. -/
lemma inc_unique {A B C I D E F I' D' E' F' : Pt} (h : Incircle I D E F A B C) (h' : Incircle I' D' E' F' A B C) :
    I = I' ∧ D = D' ∧ E = E' ∧ F = F' := by
  have hne : A ≠ B := by rintro rfl; have := h.1.1; simp [cr] at this
  obtain ⟨T, k, hT, eA, eB⟩ := frame A B hne
  rw [← hT.inj, ← hT.inj D, ← hT.inj E, ← hT.inj F]
  replace h := (hT.incircle ..).2 h
  replace h' := (hT.incircle ..).2 h'
  generalize T A = A at *
  generalize T B = B at *
  generalize T C = C at *
  obtain ⟨v, r, v0, v1, r0, M0, i1, i2, i3, i4, i5⟩ := inc_frame eA eB h
  obtain ⟨w, s, w0, w1, s0, N0, j1, j2, j3, j4, j5⟩ := inc_frame eA eB h'
  have key : ∀ v r : ℝ, 0 < v → v < 1 → 0 < v * (1 - v) - r ^ 2 →
      C = !₂[(v ^ 2 - r ^ 2) * (1 - v) / (v * (1 - v) - r ^ 2), 2 * r * v * (1 - v) / (v * (1 - v) - r ^ 2)] →
      dist A C - dist B C = 2 * v - 1 ∧ C 1 * r ^ 2 + 2 * (v * (1 - v)) * r - C 1 * (v * (1 - v)) = 0 ∧ 0 ≤ C 1 * r := by
    intro v r v0 v1 M0 hC
    have b0 : 0 < 1 - v := by linarith
    have a1 : dist A C = (v ^ 2 + r ^ 2) * (1 - v) / (v * (1 - v) - r ^ 2) := by
      rw [← abs_of_nonneg (dist_nonneg (x := A) (y := C)), ← abs_of_nonneg (by positivity : 0 ≤ (v ^ 2 + r ^ 2) * (1 - v) / (v * (1 - v) - r ^ 2)),
        ← sq_eq_sq_iff_abs_eq_abs, dist_sq, eA, hC]
      simp; field_simp; ring
    have a2 : dist B C = ((1 - v) ^ 2 + r ^ 2) * v / (v * (1 - v) - r ^ 2) := by
      rw [← abs_of_nonneg (dist_nonneg (x := B) (y := C)), ← abs_of_nonneg (by positivity : 0 ≤ ((1 - v) ^ 2 + r ^ 2) * v / (v * (1 - v) - r ^ 2)),
        ← sq_eq_sq_iff_abs_eq_abs, dist_sq, eB, hC]
      simp; field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, a2]; field_simp; ring
    · rw [hC]; simp; field_simp; ring
    · rw [hC]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show 2 * r * v * (1 - v) / (v * (1 - v) - r ^ 2) * r = 2 * r ^ 2 * v * (1 - v) / (v * (1 - v) - r ^ 2) by ring]
      positivity
  obtain ⟨k1, k2, k3⟩ := key v r v0 v1 M0 i3
  obtain ⟨l1, l2, l3⟩ := key w s w0 w1 N0 j3
  obtain rfl : v = w := by linarith
  obtain rfl : r = s := by
    have h1 : (r - s) * (C 1 * (r + s) + 2 * (v * (1 - v))) = 0 := by linear_combination k2 - l2
    have h2 : 0 < v * (1 - v) := mul_pos v0 (by linarith)
    linarith [(mul_eq_zero.1 h1).resolve_right (by nlinarith)]
  exact ⟨i1.trans j1.symm, i5.trans j5.symm, i4.trans j4.symm, i2.trans j2.symm⟩

lemma Sim.hom {T : Pt → Pt} {k : ℝ} (h : Sim T k) (O : Pt) (m : ℝ) (P : Pt) : T (hom O m P) = _root_.hom (T O) m (T P) := by
  have key : ∀ R', _root_.dot (T O) (T (_root_.hom O m P)) (T O) R' = m * _root_.dot (T O) (T P) (T O) R' := by
    intro R'
    obtain ⟨R, rfl⟩ := h.sur R'
    rw [h.dot, h.dot]; simp [_root_.dot, _root_.hom]; ring
  have k0 := key !₂[T O 0 + 1, T O 1]
  have k1 := key !₂[T O 0, T O 1 + 1]
  simp [_root_.dot] at k0 k1
  apply pt_ext
  · change _ = T O 0 + m * (T P 0 - T O 0); linarith
  · change _ = T O 1 + m * (T P 1 - T O 1); linarith

/-- `P` lies on ray `AB`. -/
def OnRay (P A B : Pt) : Prop := OnLine P A B ∧ 0 ≤ dot A B A P

/-- A point of a circle through `(0,0)`, on a line through `(0,0)` with unit direction `u`. -/
lemma on_circ {s u0 u1 x y : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) (h1 : u0 * y - u1 * x = 0) (h2 : x ^ 2 + y ^ 2 = x + s * y)
    (h3 : ¬(x = 0 ∧ y = 0)) : x = (u0 + s * u1) * u0 ∧ y = (u0 + s * u1) * u1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = x * u0 + y * u1 := ⟨_, rfl⟩
  have ex : x = k * u0 := by rw [hk]; linear_combination (-x) * hu - u1 * h1
  have ey : y = k * u1 := by rw [hk]; linear_combination (-y) * hu + u0 * h1
  have k0 : k ≠ 0 := by rintro rfl; exact h3 ⟨by linarith, by linarith⟩
  have : k = u0 + s * u1 := by
    apply mul_left_cancel₀ k0
    rw [ex, ey] at h2; linear_combination h2 - k ^ 2 * hu
  rw [← this]; exact ⟨ex, ey⟩

lemma unit {x y : ℝ} (h : ¬(x = 0 ∧ y = 0)) : ∃ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 ∧ u0 * y - u1 * x = 0 ∧
    ∃ k, k ≠ 0 ∧ x = k * u0 ∧ y = k * u1 := by
  have hn : 0 < x ^ 2 + y ^ 2 := by
    by_contra h'; push Not at h'
    exact h ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  obtain ⟨n, n0, n2⟩ : ∃ n, 0 < n ∧ n ^ 2 = x ^ 2 + y ^ 2 := ⟨√_, Real.sqrt_pos.2 hn, Real.sq_sqrt hn.le⟩
  exact ⟨x / n, y / n, by field_simp; linarith, by field_simp; ring, n, n0.ne', by field_simp, by field_simp⟩

lemma core (P Q A B C D X Y Z O O' : Pt) (eP : P = !₂[0, 0]) (eQ : Q = !₂[1, 0])
    (o1 : dist O P = dist O Q) (o2 : dist O P = dist O A) (o3 : dist O P = dist O C) (o4 : dist O P = dist O Y)
    (o1' : dist O' P = dist O' Q) (o2' : dist O' P = dist O' B) (o3' : dist O' P = dist O' D) (o4' : dist O' P = dist O' Z)
    (hA : A ≠ P) (hB : B ≠ P) (hC : C ≠ P) (hD : D ≠ P) (hY : Y ≠ P) (hZ : Z ≠ P) (hAC : A ≠ C) (hBD : B ≠ D) (hAB : A ≠ B)
    (h1 : OnLine P A B) (h2 : OnLine P C D) (hX1 : OnLine X A C) (hX2 : OnLine X B D)
    (hY1 : Para P Y B D) (hZ1 : Para P Z A C) : ∃ d0 d1 : ℝ, ¬(d0 = 0 ∧ d1 = 0) ∧
      ∀ S, S = X ∨ S = Y ∨ S = Z → (S 0 - Q 0) * d1 - (S 1 - Q 1) * d0 = 0 := by
  obtain ⟨a0, a1, rfl⟩ := pt_eq A
  obtain ⟨b0, b1, rfl⟩ := pt_eq B
  obtain ⟨c0, c1, rfl⟩ := pt_eq C
  obtain ⟨d0, d1, rfl⟩ := pt_eq D
  obtain ⟨x0, x1, rfl⟩ := pt_eq X
  obtain ⟨y0, y1, rfl⟩ := pt_eq Y
  obtain ⟨z0, z1, rfl⟩ := pt_eq Z
  obtain ⟨p0, p1, rfl⟩ := pt_eq O
  obtain ⟨q0, q1, rfl⟩ := pt_eq O'
  subst eP eQ
  rw [dist_eq_iff] at o1 o2 o3 o4 o1' o2' o3' o4'
  simp only [ne_eq, WithLp.toLp.injEq, Matrix.vecCons_inj, and_true] at hA hB hC hD hY hZ hAC hBD hAB
  simp [OnLine, Para, cr] at o1 o2 o3 o4 o1' o2' o3' o4' h1 h2 hX1 hX2 hY1 hZ1
  obtain rfl : p0 = 1 / 2 := by linarith
  obtain rfl : q0 = 1 / 2 := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * p1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * q1 := ⟨_, rfl⟩
  have c1' : ∀ x y : ℝ, (1 / 2) ^ 2 + p1 ^ 2 = (1 / 2 - x) ^ 2 + (p1 - y) ^ 2 → x ^ 2 + y ^ 2 = x + s * y := by
    intro x y h; rw [hs]; linear_combination (-1) * h
  have c2' : ∀ x y : ℝ, (1 / 2) ^ 2 + q1 ^ 2 = (1 / 2 - x) ^ 2 + (q1 - y) ^ 2 → x ^ 2 + y ^ 2 = x + t * y := by
    intro x y h; rw [ht]; linear_combination (-1) * h
  obtain ⟨u0, u1, hu, hu1, k, k0, ka0, ka1⟩ := unit hA
  obtain ⟨v0, v1, hv, hv1, l, l0, la0, la1⟩ := unit hC
  obtain ⟨A0, A1⟩ := on_circ hu hu1 (c1' _ _ o2) hA
  obtain ⟨C0, C1⟩ := on_circ hv hv1 (c1' _ _ o3) hC
  obtain ⟨B0, B1⟩ := on_circ hu (by
    apply mul_left_cancel₀ k0; rw [ka0, ka1] at h1; linear_combination h1) (c2' _ _ o2') hB
  obtain ⟨D0, D1⟩ := on_circ hv (by
    apply mul_left_cancel₀ l0; rw [la0, la1] at h2; linear_combination h2) (c2' _ _ o3') hD
  have oy := c1' _ _ o4
  have oz := c2' _ _ o4'
  clear o1 o2 o3 o4 o1' o2' o3' o4' c1' c2' hu1 hv1 ka0 ka1 la0 la1 h1 h2 k0 l0 k l
  subst A0 A1 B0 B1 C0 C1 D0 D1
  have st : s - t ≠ 0 := by
    intro h; obtain rfl : s = t := by linarith
    exact hAB ⟨rfl, rfl⟩
  have det : u0 * v1 - u1 * v0 ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ : ∃ m, m = u0 * v0 + u1 * v1 := ⟨_, rfl⟩
    have e0 : v0 = m * u0 := by rw [hm]; linear_combination (-v0) * hu - u1 * h
    have e1 : v1 = m * u1 := by rw [hm]; linear_combination (-v1) * hu + u0 * h
    have m2 : m ^ 2 = 1 := by rw [e0, e1] at hv; linear_combination hv - m ^ 2 * hu
    apply hAC; rw [e0, e1]
    constructor
    · linear_combination (-(u0 + s * u1) * u0) * m2
    · linear_combination (-(u0 + s * u1) * u1) * m2
  have hu : u0 ^ 2 + u1 ^ 2 - 1 = 0 := by linarith
  have hv : v0 ^ 2 + v1 ^ 2 - 1 = 0 := by linarith
  obtain ⟨e0, he0⟩ : ∃ e, e = (v0 + t * v1) * v0 - (u0 + t * u1) * u0 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e, e = (v0 + t * v1) * v1 - (u0 + t * u1) * u1 := ⟨_, rfl⟩
  have e00 : ¬(e0 = 0 ∧ e1 = 0) := fun h => hBD ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨f0, hf0⟩ : ∃ e, e = (v0 + s * v1) * v0 - (u0 + s * u1) * u0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ e, e = (v0 + s * v1) * v1 - (u0 + s * u1) * u1 := ⟨_, rfl⟩
  have f00 : ¬(f0 = 0 ∧ f1 = 0) := fun h => hAC ⟨by linarith [h.1], by linarith [h.2]⟩
  have pos : ∀ x y : ℝ, ¬(x = 0 ∧ y = 0) → x ^ 2 + y ^ 2 ≠ 0 := by
    intro x y h h'
    exact h ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  have en := pos _ _ e00
  have fn := pos _ _ f00
  -- `Y` and `Z`
  have par : ∀ s x y e0 e1 : ℝ, ¬(x = 0 ∧ y = 0) → e0 ^ 2 + e1 ^ 2 ≠ 0 → x ^ 2 + y ^ 2 = x + s * y → x * e1 - y * e0 = 0 →
      (e0 ^ 2 + e1 ^ 2) * x = (e0 + s * e1) * e0 ∧ (e0 ^ 2 + e1 ^ 2) * y = (e0 + s * e1) * e1 := by
    intro s x y e0 e1 h1 h2 h3 h4
    obtain ⟨k, hk⟩ : ∃ k, k = (x * e0 + y * e1) / (e0 ^ 2 + e1 ^ 2) := ⟨_, rfl⟩
    rw [eq_div_iff h2] at hk
    have ex : x = k * e0 := by apply mul_left_cancel₀ h2; linear_combination (-e0) * hk + e1 * h4
    have ey : y = k * e1 := by apply mul_left_cancel₀ h2; linear_combination (-e1) * hk - e0 * h4
    have k0 : k ≠ 0 := by rintro rfl; exact h1 ⟨by linarith, by linarith⟩
    have : k * (e0 ^ 2 + e1 ^ 2) = e0 + s * e1 := by
      apply mul_left_cancel₀ k0; rw [ex, ey] at h3; linear_combination h3
    rw [← this, ex, ey]; constructor <;> ring
  obtain ⟨Y0, Y1⟩ := par s y0 y1 e0 e1 hY en oy (by rw [he0, he1]; linear_combination hY1)
  obtain ⟨Z0, Z1⟩ := par t z0 z1 f0 f1 hZ fn oz (by rw [hf0, hf1]; linear_combination hZ1)
  -- `X`
  obtain ⟨m, hm⟩ : ∃ m, m = (x0 * v1 - x1 * v0) / (u0 * v1 - u1 * v0) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (u0 * x1 - u1 * x0) / (u0 * v1 - u1 * v0) := ⟨_, rfl⟩
  rw [eq_div_iff det] at hm hn
  have X0 : x0 = m * u0 + n * v0 := by apply mul_left_cancel₀ det; linear_combination (-u0) * hm - v0 * hn
  have X1 : x1 = m * u1 + n * v1 := by apply mul_left_cancel₀ det; linear_combination (-u1) * hm - v1 * hn
  have r1 : m * (v0 + s * v1) + n * (u0 + s * u1) = (u0 + s * u1) * (v0 + s * v1) := by
    apply mul_left_cancel₀ det; rw [X0, X1] at hX1; linear_combination (-1) * hX1
  have r2 : m * (v0 + t * v1) + n * (u0 + t * u1) = (u0 + t * u1) * (v0 + t * v1) := by
    apply mul_left_cancel₀ det; rw [X0, X1] at hX2; linear_combination (-1) * hX2
  have M1 : (u0 * v1 - u1 * v0) * m = (u0 + s * u1) * (u0 + t * u1) * v1 := by
    apply mul_left_cancel₀ st; linear_combination (u0 + t * u1) * r1 - (u0 + s * u1) * r2
  have N1 : (u0 * v1 - u1 * v0) * n = -((v0 + s * v1) * (v0 + t * v1) * u1) := by
    apply mul_left_cancel₀ st; linear_combination (v0 + s * v1) * r2 - (v0 + t * v1) * r1
  have dX0 : (u0 * v1 - u1 * v0) * x0 = (u0 + s * u1) * (u0 + t * u1) * v1 * u0 - (v0 + s * v1) * (v0 + t * v1) * u1 * v0 := by
    rw [X0]; linear_combination u0 * M1 + v0 * N1
  have dX1 : (u0 * v1 - u1 * v0) * x1 = (u0 + s * u1) * (u0 + t * u1) * v1 * u1 - (v0 + s * v1) * (v0 + t * v1) * u1 * v1 := by
    rw [X1]; linear_combination u1 * M1 + v1 * N1
  refine ⟨e0 * s - e1, e0 + e1 * s, fun ⟨h1, h2⟩ => e00 ?_, ?_⟩
  · have s1 : s ^ 2 + 1 ≠ 0 := by positivity
    exact ⟨by apply mul_left_cancel₀ s1; linear_combination s * h1 + h2, by apply mul_left_cancel₀ s1; linear_combination s * h2 - h1⟩
  · rintro S (rfl | rfl | rfl) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · apply mul_left_cancel₀ det
      have : ((u0 * v1 - u1 * v0) * x0 - (u0 * v1 - u1 * v0)) * (e0 + e1 * s) - (u0 * v1 - u1 * v0) * x1 * (e0 * s - e1) = 0 := by
        rw [dX0, dX1, he0, he1]
        linear_combination (-s*t^2*u1^3*v1 + s*t^2*u1*v1^3 - 2*s*t*u0*u1^2*v1 - t^2*u0*u1^2*v1 + s*t*u1*v0*v1^2 + t^2*u1*v0*v1^2 + s*t*u0*v1^3 - s*u0^2*u1*v1 - 2*t*u0^2*u1*v1 + 2*t*u1*v0^2*v1 + s*u0*v0*v1^2 + t*u0*v0*v1^2 + t*u1*v1^3 + u1*v0^3 - u0^3*v1 + u0*v0^2*v1 + u1*v0*v1^2 - t*u1*v1 - u1*v0)*hu + (s*t^2*u1^3*v1 - s*t^2*u1*v1^3 + s*t*u1^3*v0 + s*t*u0*u1^2*v1 + t^2*u0*u1^2*v1 - 2*s*t*u1*v0*v1^2 - t^2*u1*v0*v1^2 + s*u0*u1^2*v0 + t*u0*u1^2*v0 - t*u1^3*v1 - s*u1*v0^2*v1 - 2*t*u1*v0^2*v1 - u1^3*v0 - u1*v0^3 + t*u1*v1 + u1*v0)*hv
      linear_combination this
    · apply mul_left_cancel₀ en
      linear_combination (e0 + e1 * s) * Y0 - (e0 * s - e1) * Y1
    · apply mul_left_cancel₀ fn
      have : ((f0 ^ 2 + f1 ^ 2) * z0 - (f0 ^ 2 + f1 ^ 2)) * (e0 + e1 * s) - (f0 ^ 2 + f1 ^ 2) * z1 * (e0 * s - e1) = 0 := by
        rw [Z0, Z1, he0, he1, hf0, hf1]
        linear_combination (s^3*t*u1^4 - s^2*t^2*u1^4 - 2*s^3*t*u1^2*v1^2 + 2*s^2*t^2*u1^2*v1^2 + s^3*t*v1^4 - s^2*t^2*v1^4 + s^3*u0*u1^3 + s^2*t*u0*u1^3 - 2*s*t^2*u0*u1^3 - s^3*u1^2*v0*v1 - s^2*t*u1^2*v0*v1 + 2*s*t^2*u1^2*v0*v1 - s^3*u0*u1*v1^2 - s^2*t*u0*u1*v1^2 + 2*s*t^2*u0*u1*v1^2 + s^3*v0*v1^3 + s^2*t*v0*v1^3 - 2*s*t^2*v0*v1^3 + 2*s^2*u0^2*u1^2 - s*t*u0^2*u1^2 - t^2*u0^2*u1^2 - 3*s^2*u1^2*v0^2 + 2*s*t*u1^2*v0^2 + t^2*u1^2*v0^2 - 2*s^2*u0*u1*v0*v1 + 2*t^2*u0*u1*v0*v1 - s^2*u0^2*v1^2 + s*t*u0^2*v1^2 - 2*s^2*u1^2*v1^2 + s*t*u1^2*v1^2 + t^2*u1^2*v1^2 + 3*s^2*v0^2*v1^2 - 2*s*t*v0^2*v1^2 - t^2*v0^2*v1^2 + s^2*v1^4 - s*t*v1^4 + s*u0^3*u1 - t*u0^3*u1 - 2*s*u0*u1*v0^2 + 2*t*u0*u1*v0^2 - s*u0^2*v0*v1 + t*u0^2*v0*v1 + 2*s*v0^3*v1 - 2*t*v0^3*v1 - s*u0*u1*v1^2 + t*u0*u1*v1^2 + s*v0*v1^3 - t*v0*v1^3 + 2*s^2*u1^2 - s*t*u1^2 - t^2*u1^2 - s^2*v1^2 + s*t*v1^2 + s*u0*u1 - t*u0*u1 - s*v0*v1 + t*v0*v1)*hu + (-s^3*t*u1^4 + s^2*t^2*u1^4 + 2*s^3*t*u1^2*v1^2 - 2*s^2*t^2*u1^2*v1^2 - s^3*t*v1^4 + s^2*t^2*v1^4 - s^3*u0*u1^3 - s^2*t*u0*u1^3 + 2*s*t^2*u0*u1^3 + s^3*u1^2*v0*v1 + s^2*t*u1^2*v0*v1 - 2*s*t^2*u1^2*v0*v1 + s^3*u0*u1*v1^2 + s^2*t*u0*u1*v1^2 - 2*s*t^2*u0*u1*v1^2 - s^3*v0*v1^3 - s^2*t*v0*v1^3 + 2*s*t^2*v0*v1^3 + 2*s^2*u1^4 - s*t*u1^4 - t^2*u1^4 + s^2*u1^2*v0^2 - s*t*u1^2*v0^2 + 2*s^2*u0*u1*v0*v1 - 2*t^2*u0*u1*v0*v1 - s^2*u1^2*v1^2 + s*t*u1^2*v1^2 - 2*s^2*v0^2*v1^2 + s*t*v0^2*v1^2 + t^2*v0^2*v1^2 + s*u0*u1^3 - t*u0*u1^3 + s*u0*u1*v0^2 - t*u0*u1*v0^2 - s*u1^2*v0*v1 + t*u1^2*v0*v1 - s*v0^3*v1 + t*v0^3*v1 - 2*s^2*u1^2 + s*t*u1^2 + t^2*u1^2 + s^2*v1^2 - s*t*v1^2 - s*u0*u1 + t*u0*u1 + s*v0*v1 - t*v0*v1)*hv
      linear_combination this

/-- USA TST 2007 Problem 1.
Two circles with centers `O`, `O'` meet at `P` and `Q` (`P ≠ Q`). `AC` is a chord of the first circle, `BD` a chord of the
second one (`A ≠ C`, `B ≠ D`). Segment `AB` and ray `CD` meet at `P`; ray `BD` and segment `AC` meet at `X`. `Y ≠ P` is on
the first circle with `PY ∥ BD`, and `Z ≠ P` is on the second circle with `PZ ∥ AC`. Then `Q`, `X`, `Y`, `Z` are collinear.
Reading: the points `A`, `B`, `C`, `D` are different from `P` (they are ends of chords, `P` is a crossing point). -/
theorem tst2007_p1 (P Q A B C D X Y Z O O' : Pt) (hPQ : P ≠ Q)
    (o1 : dist O P = dist O Q) (o2 : dist O P = dist O A) (o3 : dist O P = dist O C) (o4 : dist O P = dist O Y)
    (o1' : dist O' P = dist O' Q) (o2' : dist O' P = dist O' B) (o3' : dist O' P = dist O' D) (o4' : dist O' P = dist O' Z)
    (hA : A ≠ P) (hB : B ≠ P) (hC : C ≠ P) (hD : D ≠ P) (hY : Y ≠ P) (hZ : Z ≠ P) (hAC : A ≠ C) (hBD : B ≠ D)
    (h1 : P ∈ segment ℝ A B) (h2 : OnRay P C D) (hX1 : X ∈ segment ℝ A C) (hX2 : OnRay X B D)
    (hY1 : Para P Y B D) (hZ1 : Para P Z A C) : Collinear ℝ ({Q, X, Y, Z} : Set Pt) := by
  have sl : ∀ P Q R : Pt, P ∈ segment ℝ Q R → OnLine P Q R := by
    intro P Q R h; have := ((mem_seg _ _ _).1 h).1; simp only [OnLine, cr] at *; linear_combination this
  have hAB : A ≠ B := by
    rintro rfl; rw [segment_same] at h1; exact hA h1.symm
  obtain ⟨T, k, hT, eP, eQ⟩ := frame P Q hPQ
  obtain ⟨d0, d1, hd, h⟩ := core (T P) (T Q) (T A) (T B) (T C) (T D) (T X) (T Y) (T Z) (T O) (T O') eP eQ
    ((hT.dist ..).2 o1) ((hT.dist ..).2 o2) ((hT.dist ..).2 o3) ((hT.dist ..).2 o4)
    ((hT.dist ..).2 o1') ((hT.dist ..).2 o2') ((hT.dist ..).2 o3') ((hT.dist ..).2 o4')
    (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj])
    (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj])
    ((hT.onLine ..).2 (sl _ _ _ h1)) ((hT.onLine ..).2 h2.1) ((hT.onLine ..).2 (sl _ _ _ hX1)) ((hT.onLine ..).2 hX2.1)
    ((hT.para ..).2 hY1) ((hT.para ..).2 hZ1)
  -- a point `E` on the common line
  obtain ⟨E, hE⟩ := hT.sur !₂[T Q 0 + d0, T Q 1 + d1]
  have hQE : Q ≠ E := by
    intro h'; rw [← h'] at hE
    have h0 := congrFun (congrArg WithLp.ofLp hE) 0
    have h1 := congrFun (congrArg WithLp.ofLp hE) 1
    simp at h0 h1; exact hd ⟨h0, h1⟩
  have on : ∀ S, S = X ∨ S = Y ∨ S = Z → OnLine S Q E := by
    intro S hS
    rw [← hT.onLine]
    have := h (T S) (by rcases hS with rfl | rfl | rfl <;> simp)
    simp only [OnLine, cr, hE, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1) * this
  have hc : ∀ S, OnLine S Q E → S ∈ line[ℝ, Q, E] := by
    intro S hS
    exact (col_of hS).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hQE
  refine (collinear_insert_insert_insert_left_of_mem_affineSpan_pair (hc X (on X (by simp))) (hc Y (on Y (by simp)))
    (hc Z (on Z (by simp)))).subset ?_
  intro S hS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS ⊢
  tauto

#print axioms tst2007_p1
