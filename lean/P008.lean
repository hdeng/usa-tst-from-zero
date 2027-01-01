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

/-- `P`, `Q`, `R` are on the sides `BC`, `CA`, `AB`, and `PQR` is equilateral. -/
def Fits (P Q R A B C : Pt) : Prop :=
  P ∈ segment ℝ B C ∧ Q ∈ segment ℝ C A ∧ R ∈ segment ℝ A B ∧ dist P Q = dist Q R ∧ dist Q R = dist R P

/-- `PQR` fits and has the smallest area of all equilateral triangles that fit (`|cr P Q P R|` is twice the area). -/
def MinFit (P Q R A B C : Pt) : Prop :=
  Fits P Q R A B C ∧ ∀ P' Q' R', Fits P' Q' R' A B C → |cr P Q P R| / 2 ≤ |cr P' Q' P' R'| / 2

lemma Fits.swap {P Q R A B C : Pt} (h : Fits P Q R A B C) : Fits P R Q A C B := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rwa [segment_symm], by rwa [segment_symm], by rwa [segment_symm], ?_, ?_⟩
  · rw [dist_comm P R, dist_comm R Q, ← h5]
  · rw [dist_comm R Q, dist_comm Q P, h4]

lemma MinFit.swap {P Q R A B C : Pt} (h : MinFit P Q R A B C) : MinFit P R Q A C B := by
  refine ⟨h.1.swap, fun P' Q' R' h' => ?_⟩
  have e : ∀ X Y Z : Pt, |cr X Y X Z| = |cr X Z X Y| := by
    intro X Y Z; rw [show cr X Y X Z = -cr X Z X Y by simp only [cr]; ring, abs_neg]
  rw [e P R Q, e P' Q' R']; exact h.2 _ _ _ h'.swap

lemma equi_area {P Q R : Pt} (h1 : dist P Q = dist Q R) (h2 : dist Q R = dist R P) : 4 * cr P Q P R ^ 2 = 3 * (dist Q R ^ 2) ^ 2 := by
  have a1 : dist P Q ^ 2 = dist Q R ^ 2 := by rw [h1]
  have a2 : dist R P ^ 2 = dist Q R ^ 2 := by rw [h2]
  have a3 := dist_sq Q R
  generalize dist Q R ^ 2 = s at *
  rw [dist_sq] at a1 a2
  simp only [cr]
  have e2 : 2 * ((Q 0 - P 0) * (R 0 - P 0) + (Q 1 - P 1) * (R 1 - P 1)) = s := by linear_combination a1 + a2 + a3
  have e3 : ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)) ^ 2 + ((Q 0 - P 0) * (R 0 - P 0) + (Q 1 - P 1) * (R 1 - P 1)) ^ 2
    = s * s := by
    linear_combination ((R 0 - P 0) ^ 2 + (R 1 - P 1) ^ 2) * a1 + s * a2
  linear_combination 4 * e3 - (2 * ((Q 0 - P 0) * (R 0 - P 0) + (Q 1 - P 1) * (R 1 - P 1)) + s) * e2

/-- The lower bound for the side, with the Fermat point at `(0,0)` and `A = (1,0)`. -/
lemma bound {b c : ℝ} (b0 : 0 < b) (c0 : 0 < c) {P Q R A B C : Pt} (eA : A = !₂[1, 0]) (eB : B = !₂[-b / 2, b * √3 / 2])
    (eC : C = !₂[-c / 2, -(c * √3) / 2]) (h : Fits P Q R A B C) :
    √3 * (b + c + b * c) / 2 ≤ (1 + b + c) * dist Q R ∧
    (√3 * (b + c + b * c) / 2 = (1 + b + c) * dist Q R →
      Perp A !₂[0, 0] Q R ∧ Perp B !₂[0, 0] R P ∧ Perp C !₂[0, 0] P Q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨t, -, -, eP⟩ := seg_param h1
  obtain ⟨s, -, -, eQ⟩ := seg_param h2
  obtain ⟨r, -, -, eR⟩ := seg_param h3
  have g2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have a1 : dist P Q ^ 2 = dist Q R ^ 2 := by rw [h4]
  have a2 : dist R P ^ 2 = dist Q R ^ 2 := by rw [h5]
  have a3 := dist_sq Q R
  have d0 : 0 ≤ dist Q R := dist_nonneg
  generalize dist Q R = m at *
  rw [dist_sq] at a1 a2
  have l1 : (R 1 - Q 1) ^ 2 + (R 0 - Q 0) ^ 2 = m ^ 2 := by linear_combination -a3
  have l2 : (-(1 / 2) * (P 1 - R 1) - √3 / 2 * (P 0 - R 0)) ^ 2 + (-(1 / 2) * (P 0 - R 0) + √3 / 2 * (P 1 - R 1)) ^ 2 = m ^ 2 := by
    linear_combination a2 + ((P 1 - R 1) ^ 2 + (P 0 - R 0) ^ 2) / 4 * g2
  have l3 : (-(1 / 2) * (Q 1 - P 1) + √3 / 2 * (Q 0 - P 0)) ^ 2 + (-(1 / 2) * (Q 0 - P 0) - √3 / 2 * (Q 1 - P 1)) ^ 2 = m ^ 2 := by
    linear_combination a1 + ((P 1 - Q 1) ^ 2 + (P 0 - Q 0) ^ 2) / 4 * g2
  have key : √3 * (b + c + b * c) / 2 = (R 1 - Q 1) + b * (-(1 / 2) * (P 1 - R 1) - √3 / 2 * (P 0 - R 0)) +
      c * (-(1 / 2) * (Q 1 - P 1) + √3 / 2 * (Q 0 - P 0)) := by
    rw [eP, eQ, eR, eA, eB, eC]; simp; ring
  have q1 := abs_le_of_sq_le_sq' (le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) l1) d0
  have q2 := abs_le_of_sq_le_sq' (le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) l2) d0
  have q3 := abs_le_of_sq_le_sq' (le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) l3) d0
  have p2 := mul_le_mul_of_nonneg_left q2.2 b0.le
  have p3 := mul_le_mul_of_nonneg_left q3.2 c0.le
  refine ⟨by rw [key]; linarith [q1.2], fun h => ?_⟩
  rw [key] at h
  have r1 := le_antisymm q1.2 (by linarith)
  have r2 := le_antisymm q2.2 (le_of_mul_le_mul_left (by linarith [q1.2] : b * m ≤ b * _) b0)
  have r3 := le_antisymm q3.2 (le_of_mul_le_mul_left (by linarith [q1.2] : c * m ≤ c * _) c0)
  rw [r1] at l1; rw [r2] at l2; rw [r3] at l3
  have s1 := pow_eq_zero_iff two_ne_zero |>.1 (show (R 0 - Q 0) ^ 2 = 0 by linarith)
  have s2 := pow_eq_zero_iff two_ne_zero |>.1 (show (-(1 / 2) * (P 0 - R 0) + √3 / 2 * (P 1 - R 1)) ^ 2 = 0 by linarith)
  have s3 := pow_eq_zero_iff two_ne_zero |>.1 (show (-(1 / 2) * (Q 0 - P 0) - √3 / 2 * (Q 1 - P 1)) ^ 2 = 0 by linarith)
  subst eA eB eC
  simp only [Perp, dot, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linear_combination -s1, by linear_combination -b * s2, by linear_combination -c * s3⟩

/-- The bound is reached. -/
lemma reached {b c : ℝ} (b0 : 0 < b) (c0 : 0 < c) {A B C : Pt} (eA : A = !₂[1, 0]) (eB : B = !₂[-b / 2, b * √3 / 2])
    (eC : C = !₂[-c / 2, -(c * √3) / 2]) :
    ∃ P Q R, Fits P Q R A B C ∧ √3 * (b + c + b * c) / 2 = (1 + b + c) * dist Q R := by
  have g2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < 1 + b + c := by positivity
  have mk : ∀ (U V : Pt) (x y : ℝ), 0 ≤ x → 0 ≤ y → x + y = 1 →
      (!₂[x * U 0 + y * V 0, x * U 1 + y * V 1] : Pt) ∈ segment ℝ U V := by
    intro U V x y hx hy hxy
    exact ⟨x, y, hx, hy, hxy, pt_ext (by simp) (by simp)⟩
  have f1 := mk B C ((2 * c + 1) / (2 * (1 + b + c))) ((2 * b + 1) / (2 * (1 + b + c))) (by positivity) (by positivity) (by field_simp; ring)
  have f2 := mk C A ((b + 2) / (2 * (1 + b + c))) ((b + 2 * c) / (2 * (1 + b + c))) (by positivity) (by positivity) (by field_simp; ring)
  have f3 := mk A B ((2 * b + c) / (2 * (1 + b + c))) ((c + 2) / (2 * (1 + b + c))) (by positivity) (by positivity) (by field_simp; ring)
  refine ⟨_, _, _, ⟨f1, f2, f3, ?_, ?_⟩, ?_⟩
  · rw [dist_eq_iff, eA, eB, eC]; simp; field_simp; ring_nf; try (rw [g2]; ring)
  · rw [dist_eq_iff, eA, eB, eC]; simp; field_simp; ring_nf; try (rw [g2]; ring)
  · rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, dist_sq, eA, eB, eC]; simp; field_simp; try (ring_nf; try rw [g2])

lemma side_le {P Q R P' Q' R' A B C : Pt} (h : Fits P Q R A B C) (h' : Fits P' Q' R' A B C) :
    |cr P Q P R| / 2 ≤ |cr P' Q' P' R'| / 2 ↔ dist Q R ≤ dist Q' R' := by
  have e := equi_area h.2.2.2.1 h.2.2.2.2
  have e' := equi_area h'.2.2.2.1 h'.2.2.2.2
  rw [div_le_div_iff_of_pos_right two_pos, ← sq_le_sq]
  have h0 : 0 ≤ dist Q R := dist_nonneg
  have h1 : 0 ≤ dist Q' R' := dist_nonneg
  constructor
  · intro h; exact (pow_le_pow_iff_left₀ h0 h1 (by norm_num : 4 ≠ 0)).1 (by linarith)
  · intro h; have := pow_le_pow_left₀ h0 h 4; linarith

lemma core {b c : ℝ} (b0 : 0 < b) (c0 : 0 < c) {A B C : Pt} (eA : A = !₂[1, 0]) (eB : B = !₂[-b / 2, b * √3 / 2])
    (eC : C = !₂[-c / 2, -(c * √3) / 2]) :
    (∃ P Q R, MinFit P Q R A B C) ∧ ∀ P Q R, MinFit P Q R A B C →
      Perp A !₂[0, 0] Q R ∧ Perp B !₂[0, 0] R P ∧ Perp C !₂[0, 0] P Q := by
  obtain ⟨P, Q, R, h, e⟩ := reached b0 c0 eA eB eC
  have s0 : 0 < 1 + b + c := by positivity
  constructor
  · refine ⟨P, Q, R, h, fun P' Q' R' h' => (side_le h h').2 ?_⟩
    have := (bound b0 c0 eA eB eC h').1
    rw [e] at this; exact le_of_mul_le_mul_left this s0
  · intro P' Q' R' h'
    have h1 := (side_le h'.1 h).1 (h'.2 _ _ _ h)
    have h2 := bound b0 c0 eA eB eC h'.1
    refine h2.2 (le_antisymm h2.1 ?_)
    rw [e]; exact mul_le_mul_of_nonneg_left h1 s0.le

/-- The Fermat point: `FB` and `FC` are `FA` turned by `120°` and stretched. -/
lemma fermat0 {A B C : Pt} (eA : A = !₂[0, 0]) (eB : B = !₂[1, 0]) (h1 : 0 < cr A B A C) (h2 : 0 < dot A B A C)
    (h3 : 0 < dot B A B C) (h4 : 0 < dot C A C B) :
    ∃ (F : Pt) (b c : ℝ), 0 < b ∧ 0 < c ∧ A ≠ F ∧ dot F A F B = -b / 2 * dot F A F A ∧ cr F A F B = b * √3 / 2 * dot F A F A ∧
      dot F A F C = -c / 2 * dot F A F A ∧ cr F A F C = -(c * √3) / 2 * dot F A F A := by
  subst eA eB
  obtain ⟨p, q, rfl⟩ := pt_eq C
  simp only [dot, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
  have g0 : 0 < √3 := by positivity
  have g2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have q0 : 0 < q := by linarith
  have a0 : 0 < p + q * √3 / 3 := by have : 0 < p := by linarith
                                     positivity
  have a1 : 0 < 1 - p + q * √3 / 3 := by have : 0 < 1 - p := by linarith
                                         positivity
  have a2 : 0 < p ^ 2 + q ^ 2 - p + q * √3 / 3 := by have : 0 < p ^ 2 + q ^ 2 - p := by linarith
                                                     positivity
  have N0 : 0 < 1 + p ^ 2 + q ^ 2 - p + √3 * q := by nlinarith [mul_pos g0 q0]
  generalize √3 = g at *
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + p ^ 2 + q ^ 2 - p + g * q := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = p + q * g / 3 := ⟨_, rfl⟩
  rw [← hN] at N0
  rw [← hα] at a0
  have hV : (-1 / 2 - p / 2 - q * g / 2) ^ 2 + (-g / 2 + p * g / 2 - q / 2) ^ 2 = N := by
    rw [hN]; linear_combination (q ^ 2 / 4 + (1 - p) ^ 2 / 4) * g2
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 - p + q * g / 3 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = p ^ 2 + q ^ 2 - p + q * g / 3 := ⟨_, rfl⟩
  rw [← hβ] at a1
  rw [← hγ] at a2
  obtain ⟨x, hx⟩ : ∃ x, x = α * (-1 / 2 - p / 2 - q * g / 2) / N := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = α * (-g / 2 + p * g / 2 - q / 2) / N := ⟨_, rfl⟩
  have ff : x * x + y * y = α ^ 2 / N := by 
    have : x * x + y * y = α ^ 2 * ((-1 / 2 - p / 2 - q * g / 2) ^ 2 + (-g / 2 + p * g / 2 - q / 2) ^ 2) / N ^ 2 := by rw [hx, hy]; ring
    rw [this, hV]; field_simp
  have m1 : β / α * (α ^ 2 / N) = β * α / N := by field_simp
  have m2 : γ / α * (α ^ 2 / N) = γ * α / N := by field_simp
  have k1 : x = -(α ^ 2 / N) - β * α / N / 2 := by rw [hx]; field_simp; rw [hβ, hα]; ring
  have k2 : y = -(β * α / N * g / 2) := by rw [hy]; field_simp; rw [hβ]; linear_combination q / 3 * g2
  have k3 : x * p + y * q = -(α ^ 2 / N) - γ * α / N / 2 := by rw [hx, hy]; field_simp; rw [hγ, hα]; ring
  have k4 : x * q - y * p = -(γ * α / N * g / 2) := by rw [hx, hy]; field_simp; rw [hγ]; linear_combination q / 3 * g2
  refine ⟨!₂[-x, -y], β / α, γ / α, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have e0 := congrFun (congrArg WithLp.ofLp h) 0
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    simp at e0 e1
    rw [e0, e1] at ff
    have : 0 < α ^ 2 / N := by positivity
    linarith
  all_goals simp only [dot, cr, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination k1 + (1 + β / α / 2) * ff + m1 / 2
  · linear_combination -k2 - β / α * g / 2 * ff - g / 2 * m1
  · linear_combination k3 + (1 + γ / α / 2) * ff + m2 / 2
  · linear_combination k4 + γ / α * g / 2 * ff + g / 2 * m2

lemma Sim.fits {T : Pt → Pt} {k : ℝ} (h : Sim T k) (P Q R A B C : Pt) : Fits (T P) (T Q) (T R) (T A) (T B) (T C) ↔ Fits P Q R A B C := by
  simp only [Fits, h.seg, h.dist]

lemma Sim.minFit {T : Pt → Pt} {k : ℝ} (h : Sim T k) (P Q R A B C : Pt) :
    MinFit (T P) (T Q) (T R) (T A) (T B) (T C) ↔ MinFit P Q R A B C := by
  have e : ∀ X Y Z W : Pt, |_root_.cr (T X) (T Y) (T Z) (T W)| = k * |_root_.cr X Y Z W| := by
    intro X Y Z W; rw [h.cr, abs_mul, abs_of_pos h.pos]
  simp only [MinFit, h.fits]
  refine and_congr_right fun _ => ⟨fun H P' Q' R' h' => ?_, fun H P' Q' R' h' => ?_⟩
  · have := H (T P') (T Q') (T R') ((h.fits ..).2 h')
    rw [e, e] at this
    exact le_of_mul_le_mul_left (by linarith) h.pos
  · obtain ⟨P', rfl⟩ := h.sur P'
    obtain ⟨Q', rfl⟩ := h.sur Q'
    obtain ⟨R', rfl⟩ := h.sur R'
    rw [e, e]
    have := mul_le_mul_of_nonneg_left (H P' Q' R' ((h.fits ..).1 h')) h.pos.le
    linarith

/-- The claim for a triangle with the corners in counterclockwise order. -/
lemma pos_case {A B C : Pt} (h1 : 0 < cr A B A C) (h2 : 0 < dot A B A C) (h3 : 0 < dot B A B C) (h4 : 0 < dot C A C B) :
    (∃ P Q R, MinFit P Q R A B C) ∧ ∃ F, ∀ P Q R, MinFit P Q R A B C → Perp A F Q R ∧ Perp B F R P ∧ Perp C F P Q := by
  have ab : A ≠ B := by rintro rfl; simp [cr] at h1
  obtain ⟨F, b, c, b0, c0, af, f1, f2, f3, f4⟩ : ∃ (F : Pt) (b c : ℝ), 0 < b ∧ 0 < c ∧ A ≠ F ∧ dot F A F B = -b / 2 * dot F A F A ∧
      cr F A F B = b * √3 / 2 * dot F A F A ∧ dot F A F C = -c / 2 * dot F A F A ∧ cr F A F C = -(c * √3) / 2 * dot F A F A := by
    obtain ⟨T, k, hT, eA, eB⟩ := frame A B ab
    obtain ⟨F, b, c, b0, c0, af, f1, f2, f3, f4⟩ := fermat0 eA eB ((hT.cr_pos ..).2 h1) ((hT.dot_pos ..).2 h2) ((hT.dot_pos ..).2 h3)
      ((hT.dot_pos ..).2 h4)
    obtain ⟨F, rfl⟩ := hT.sur F
    rw [hT.dot, hT.dot] at f1 f3
    rw [hT.cr, hT.dot] at f2 f4
    refine ⟨F, b, c, b0, c0, by rwa [Ne, hT.inj] at af, ?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hT.pos.ne'
    · linear_combination f1
    · linear_combination f2
    · linear_combination f3
    · linear_combination f4
  obtain ⟨T, k, hT, eF, eA⟩ := frame F A af.symm
  have g1 := congrArg (k * ·) f1
  have g2 := congrArg (k * ·) f2
  have g3 := congrArg (k * ·) f3
  have g4 := congrArg (k * ·) f4
  rw [mul_left_comm, ← hT.dot, ← hT.dot, eF, eA] at g1 g3
  rw [mul_left_comm, ← hT.cr, ← hT.dot, eF, eA] at g2 g4
  simp [dot, cr] at g1 g2 g3 g4
  have eB : T B = !₂[-b / 2, b * √3 / 2] := pt_ext (by simpa using g1) (by simpa using g2)
  have eC : T C = !₂[-c / 2, -(c * √3) / 2] := pt_ext (by simpa using g3) (by simpa using g4)
  obtain ⟨⟨P, Q, R, h⟩, H⟩ := core b0 c0 eA eB eC
  constructor
  · obtain ⟨P, rfl⟩ := hT.sur P
    obtain ⟨Q, rfl⟩ := hT.sur Q
    obtain ⟨R, rfl⟩ := hT.sur R
    exact ⟨P, Q, R, (hT.minFit ..).1 h⟩
  · refine ⟨F, fun P Q R h => ?_⟩
    have := H (T P) (T Q) (T R) ((hT.minFit ..).2 h)
    rw [← eF] at this
    exact ⟨(hT.perp ..).1 this.1, (hT.perp ..).1 this.2.1, (hT.perp ..).1 this.2.2⟩

/-- **TST 2008, problem 2.** Let `ABC` be an acute triangle. Consider all equilateral triangles `PQR` with `P`, `Q`, `R` on
the sides (segments) `BC`, `CA`, `AB`, and let `PQR` be one with the smallest area (see `Fits` and `MinFit`). Then the
perpendiculars from `A` to `QR`, from `B` to `RP` and from `C` to `PQ` have a common point `X`.

The first part says that a triangle of smallest area exists, so the claim is not about an empty set. -/
theorem tst2008_p2 (A B C : Pt) (tri : ¬Collinear ℝ ({A, B, C} : Set Pt)) (hA : ∠ B A C < Real.pi / 2)
    (hB : ∠ A B C < Real.pi / 2) (hC : ∠ A C B < Real.pi / 2) :
    (∃ P Q R, MinFit P Q R A B C) ∧
    ∀ P Q R, MinFit P Q R A B C → Q ≠ R ∧ R ≠ P ∧ P ≠ Q ∧ ∃ X, Perp A X Q R ∧ Perp B X R P ∧ Perp C X P Q := by
  rw [col_iff] at tri
  rw [ang_acute] at hA hB hC
  have nd : ∀ P Q R, Fits P Q R A B C → Q ≠ R := by
    rintro P Q R ⟨h1, h2, h3, h4, h5⟩ rfl
    rw [dist_self] at h4 h5
    obtain rfl := dist_eq_zero.1 h4
    have k1 := ((mem_seg ..).1 h1)
    have k2 := ((mem_seg ..).1 h2)
    have k3 := ((mem_seg ..).1 h3)
    apply tri
    simp only [cr, dot] at *; linear_combination k1.1 + k2.1 + k3.1
  have main : (∃ P Q R, MinFit P Q R A B C) ∧ ∃ F, ∀ P Q R, MinFit P Q R A B C → Perp A F Q R ∧ Perp B F R P ∧ Perp C F P Q := by
    rcases lt_or_gt_of_ne tri with h | h
    · obtain ⟨⟨P, Q, R, k⟩, F, H⟩ := pos_case (A := A) (B := C) (C := B) (by rw [show cr A C A B = -cr A B A C by simp only [cr]; ring]; linarith)
        (by rw [show dot A C A B = dot A B A C by simp only [dot]; ring]; exact hA) hC hB
      refine ⟨⟨P, R, Q, k.swap⟩, F, fun P Q R h => ?_⟩
      obtain ⟨a, b, c⟩ := H P R Q h.swap
      simp only [Perp, dot] at *
      exact ⟨by linear_combination -a, by linear_combination -c, by linear_combination -b⟩
    · exact pos_case h hA hB hC
  refine ⟨main.1, fun P Q R h => ?_⟩
  have n := nd P Q R h.1
  have d := dist_pos.2 n
  obtain ⟨F, H⟩ := main.2
  exact ⟨n, dist_pos.1 (by rw [← h.1.2.2.2.2]; exact d), dist_pos.1 (by rw [h.1.2.2.2.1]; exact d), F, H P Q R h⟩

#print axioms tst2008_p2
