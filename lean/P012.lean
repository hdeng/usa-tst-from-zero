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

lemma three {u v w : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (h1 : u * v * w + (1 - u) * (1 - v) * (1 - w) < u * (1 - v)) (h2 : u * v * w + (1 - u) * (1 - v) * (1 - w) < v * (1 - w))
    (h3 : u * v * w + (1 - u) * (1 - v) * (1 - w) < w * (1 - u)) : False := by
  have u1' : 0 ≤ 1 - u := by linarith
  have v1' : 0 ≤ 1 - v := by linarith
  have w1' : 0 ≤ 1 - w := by linarith
  have M0 : 0 ≤ u * v * w + (1 - u) * (1 - v) * (1 - w) := by positivity
  have p1 : 0 < u * (1 - v) := by linarith
  have p2 : 0 < v * (1 - w) := by linarith
  have p3 : 0 < w * (1 - u) := by linarith
  have a1 : 0 < u := pos_of_mul_pos_left p1 v1'
  have a2 : 0 < v := pos_of_mul_pos_left p2 w1'
  have a3 : 0 < w := pos_of_mul_pos_left p3 u1'
  have b1 : 0 < 1 - v := pos_of_mul_pos_right p1 u0
  have b2 : 0 < 1 - w := pos_of_mul_pos_right p2 v0
  have b3 : 0 < 1 - u := pos_of_mul_pos_right p3 w0
  have k1 : u * w * (2 * v - 1) < (2 * u - 1) * ((1 - v) * (1 - w)) := by linarith
  have k2 : v * u * (2 * w - 1) < (2 * v - 1) * ((1 - w) * (1 - u)) := by linarith
  have k3 : w * v * (2 * u - 1) < (2 * w - 1) * ((1 - u) * (1 - v)) := by linarith
  have up : ∀ {x y c d : ℝ}, 0 < c → 0 < d → c * x < y * d → 0 ≤ x → 0 < y := by
    intro x y c d hc hd h hx
    have : 0 ≤ c * x := by positivity
    exact pos_of_mul_pos_left (by linarith) hd.le
  have dn : ∀ {x y c d : ℝ}, 0 < c → 0 < d → c * x < y * d → y ≤ 0 → x < 0 := by
    intro x y c d hc hd h hy
    have : y * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy hd.le
    by_contra hx; push Not at hx
    have : 0 ≤ c * x := by positivity
    linarith
  have pp : 0 < (1 - v) * (1 - w) := by positivity
  have pq : 0 < (1 - w) * (1 - u) := by positivity
  have pr : 0 < (1 - u) * (1 - v) := by positivity
  have q1 : 0 < u * w := by positivity
  have q2 : 0 < v * u := by positivity
  have q3 : 0 < w * v := by positivity
  rcases le_or_gt 0 (2 * u - 1) with h | h
  · have c3 := up q3 pr k3 h
    have c2 := up q2 pq k2 c3.le
    have c1 := up q1 pp k1 c2.le
    have e1 := mul_lt_mul'' k1 k2 (by positivity) (by positivity)
    have e2 := mul_lt_mul'' e1 k3 (by positivity) (by positivity)
    have X : 0 < (2 * u - 1) * (2 * v - 1) * (2 * w - 1) := by positivity
    have e3 : (u * v * w) ^ 2 < ((1 - u) * (1 - v) * (1 - w)) ^ 2 := by
      apply lt_of_mul_lt_mul_left _ X.le; linarith
    have e4 := lt_of_pow_lt_pow_left₀ 2 (by positivity) e3
    have f1 : 1 - u ≤ u := by linarith
    have f2 : 1 - v ≤ v := by linarith
    have f3 : 1 - w ≤ w := by linarith
    have := mul_le_mul (mul_le_mul f1 f2 b1.le a1.le) f3 b2.le (by positivity)
    linarith
  · have c2 := dn q1 pp k1 h.le
    have c3 := dn q2 pq k2 c2.le
    have f1 : u ≤ 1 - u := by linarith
    have f2 : v ≤ 1 - v := by linarith
    have f3 : w ≤ 1 - w := by linarith
    have g1 : (1 - 2 * u) * ((1 - v) * (1 - w)) < u * w * (1 - 2 * v) := by linarith
    have g2 : (1 - 2 * v) * ((1 - w) * (1 - u)) < v * u * (1 - 2 * w) := by linarith
    have g3 : (1 - 2 * w) * ((1 - u) * (1 - v)) < w * v * (1 - 2 * u) := by linarith
    have x1 : 0 < 1 - 2 * u := by linarith
    have x2 : 0 < 1 - 2 * v := by linarith
    have x3 : 0 < 1 - 2 * w := by linarith
    have e1 := mul_lt_mul'' g1 g2 (by positivity) (by positivity)
    have e2 := mul_lt_mul'' e1 g3 (by positivity) (by positivity)
    have X : 0 < (1 - 2 * u) * (1 - 2 * v) * (1 - 2 * w) := by positivity
    have e3 : ((1 - u) * (1 - v) * (1 - w)) ^ 2 < (u * v * w) ^ 2 := by
      apply lt_of_mul_lt_mul_left _ X.le; linarith
    have e4 := lt_of_pow_lt_pow_left₀ 2 (by positivity) e3
    have := mul_le_mul (mul_le_mul f1 f2 a2.le b3.le) f3 a3.le (by positivity)
    linarith

/-- Twice the area of `B₁C₁D₁`, for `A = (0,0)`, `B = (1,0)`, `D = (0,1)`, `C = (p,q)`. -/
def mid (p q s t y : ℝ) : ℝ := (t * p - (1 + s * (p - 1))) * (y - s * q) - (1 + t * (q - 1) - s * q) * (0 - (1 + s * (p - 1)))

lemma tool2' {p q s t y : ℝ} (hp : 1 < p) (q0 : 0 < q) (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (h1 : mid p q s t y < s * q) (h2 : mid p q s t y < (1 - y) * (t * p)) (h3 : mid p q s t y < (p + q - 1) * ((1 - s) * (1 - t))) :
    False := by
  have p1 : 0 < p - 1 := by linarith
  have p0 : 0 < p := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + q / (p - 1)) * p := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have y1' : 0 ≤ 1 - y := by linarith
  have h : ∀ X Y, T * X = Y → ∀ Z, mid p q s t y = T * Z → mid p q s t y < Y → Z < X := by
    intro X Y h1 Z h2 h3; rw [h2, ← h1] at h3; exact lt_of_mul_lt_mul_left h3 T0.le
  have hM : mid p q s t y = T * ((1 - t) * ((1 + s * (p - 1)) / p) * ((1 - y) / (1 + q / (p - 1))) +
      (1 - (1 - t)) * (1 - (1 + s * (p - 1)) / p) * (1 - (1 - y) / (1 + q / (p - 1)))) := by
    rw [hT, mid]; field_simp; ring
  refine three (u := 1 - t) (v := (1 + s * (p - 1)) / p) (w := (1 - y) / (1 + q / (p - 1))) (by linarith) (by linarith)
    (by positivity) ?_ (by positivity) ?_ (h _ _ ?_ _ hM h3) (h _ _ rfl _ hM (lt_of_lt_of_le h1 ?_)) (h _ _ ?_ _ hM h2)
  · rw [div_le_one p0]; nlinarith
  · rw [div_le_one (by positivity)]; have : 0 < q / (p - 1) := by positivity
    linarith
  · rw [hT]; field_simp; ring
  · have : T * ((1 + s * (p - 1)) / p * (1 - (1 - y) / (1 + q / (p - 1)))) = s * q + (q / (p - 1) + y + y * (s * (p - 1))) := by
      rw [hT]; field_simp; ring
    rw [this]; have : 0 ≤ q / (p - 1) + y + y * (s * (p - 1)) := by positivity
    linarith
  · rw [hT]; field_simp; ring

lemma tool2 {p q s t y : ℝ} (hp : 1 ≤ p) (q0 : 0 < q) (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (h1 : mid p q s t y < s * q) (h2 : mid p q s t y < (1 - y) * (t * p)) (h3 : mid p q s t y < (p + q - 1) * ((1 - s) * (1 - t))) :
    False := by
  have cm : Continuous (fun p => mid p q s t y) := by unfold mid; fun_prop
  have e1 := (cm.tendsto p).eventually_lt (tendsto_const_nhds (x := s * q)) h1
  have e2 := (cm.tendsto p).eventually_lt ((by fun_prop : Continuous fun p : ℝ => (1 - y) * (t * p)).tendsto p) h2
  have e3 := (cm.tendsto p).eventually_lt ((by fun_prop : Continuous fun p : ℝ => (p + q - 1) * ((1 - s) * (1 - t))).tendsto p) h3
  obtain ⟨p', ⟨⟨k1, k2⟩, k3⟩, k4⟩ := ((((e1.and e2).and e3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi p ∈ nhdsWithin p (Set.Ioi p))).exists
  exact tool2' (lt_of_le_of_lt hp k4) q0 s0 s1 t0 t1 y0 y1 k1 k2 k3

/-- The sum of the two smallest of four numbers. -/
noncomputable def twoSmall (a b c d : ℝ) : ℝ := min (a + b) (min (a + c) (min (a + d) (min (b + c) (min (b + d) (c + d)))))

lemma two_le (a b c d : ℝ) : twoSmall a b c d ≤ a + b ∧ twoSmall a b c d ≤ a + c ∧ twoSmall a b c d ≤ a + d ∧
    twoSmall a b c d ≤ b + c ∧ twoSmall a b c d ≤ b + d ∧ twoSmall a b c d ≤ c + d := by
  simp [twoSmall]

lemma two_rot (a b c d : ℝ) : twoSmall b c d a = twoSmall a b c d := by
  simp only [twoSmall, add_comm]; apply le_antisymm <;> simp only [le_min_iff, min_le_iff] <;> simp [add_comm]

lemma amgm {a b u v : ℝ} (a0 : 0 ≤ a) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h : u * v = a * b) (hab : a ≤ b) : 2 * a ≤ u + v := by
  have h1 : (2 * a) ^ 2 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v), mul_le_mul_of_nonneg_left hab a0]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1

/-- All areas doubled: `a = AA₁D₁`, `b = BB₁A₁`, `c = CC₁B₁`, `d = DD₁C₁`. -/
lemma half {p q x s t y : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (x0 : 0 ≤ x) (x1 : x ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) {a b c d S : ℝ} (ha : a = x * y) (hb : b = (1 - x) * (s * q))
    (hc : c = (p + q - 1) * ((1 - s) * (1 - t))) (hd : d = (1 - y) * (t * p))
    (hS : S = (1 + s * (p - 1) - x) * y + s * q * x + mid p q s t y) :
    (a ≤ b → a + b ≤ S ∨ a + c ≤ S ∨ a + d ≤ S) ∧ (b ≤ a → 2 * b ≤ S) := by
  have q0 : 0 < q := by linarith
  have p0 : 0 < p := by linarith
  have x1' : 0 ≤ 1 - x := by linarith
  have s1' : 0 ≤ 1 - s := by linarith
  have t1' : 0 ≤ 1 - t := by linarith
  have y1' : 0 ≤ 1 - y := by linarith
  have pq : 0 ≤ p + q - 1 := by linarith
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have sq0 : 0 ≤ s * q := by positivity
  have bs : b ≤ s * q := by rw [hb]; nlinarith
  have M : b ≤ mid p q s t y ∨ c ≤ mid p q s t y ∨ d ≤ mid p q s t y := by
    by_contra h; push Not at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [hc] at h2; rw [hd] at h3
    exact tool2 hp q0 s0 s1 t0 t1 y0 y1 (lt_of_lt_of_le h1 bs) h3 h2
  have T : (1 - x) * y + s * q * x ≤ (1 + s * (p - 1) - x) * y + s * q * x := by
    have : 0 ≤ s * (p - 1) * y := mul_nonneg (mul_nonneg s0 (by linarith)) y0
    linarith
  have e : (1 - x) * y * (s * q * x) = a * b := by rw [ha, hb]; ring
  have u0 : 0 ≤ (1 - x) * y := by positivity
  have v0 : 0 ≤ s * q * x := by positivity
  constructor
  · intro h
    have := amgm a0 u0 v0 e h
    rcases M with h1 | h1 | h1
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · intro h
    have := amgm b0 u0 v0 (by rw [e]; ring) h
    rcases M with h1 | h1 | h1 <;> linarith

/-- Everything in numbers; all areas are doubled. -/
lemma nums {p q x s t y : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (x0 : 0 ≤ x) (x1 : x ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    twoSmall (x * y) ((1 - x) * (s * q)) ((p + q - 1) * ((1 - s) * (1 - t))) ((1 - y) * (t * p)) ≤
      (1 + s * (p - 1) - x) * y + s * q * x + mid p q s t y := by
  obtain ⟨g1, g2, g3, -, g5, -⟩ := two_le (x * y) ((1 - x) * (s * q)) ((p + q - 1) * ((1 - s) * (1 - t))) ((1 - y) * (t * p))
  obtain ⟨h1, h2⟩ := half hp hq x0 x1 s0 s1 t0 t1 y0 y1 rfl rfl rfl rfl rfl
  obtain ⟨h3, h4⟩ := half hq hp y0 y1 t0 t1 s0 s1 x0 x1 rfl rfl rfl rfl rfl
  have e : (1 + t * (q - 1) - y) * x + t * p * y + mid q p t s x = (1 + s * (p - 1) - x) * y + s * q * x + mid p q s t y := by
    simp only [mid]; ring
  have e1 : y * x = x * y := by ring
  have e2 : (q + p - 1) * ((1 - t) * (1 - s)) = (p + q - 1) * ((1 - s) * (1 - t)) := by ring
  rw [e, e1] at h3 h4
  rw [e2] at h3
  generalize twoSmall _ _ _ _ = z at *
  rcases le_total (x * y) ((1 - x) * (s * q)) with h | h
  · rcases h1 h with h | h | h <;> linarith
  · rcases le_total (x * y) ((1 - y) * (t * p)) with h' | h'
    · rcases h3 h' with h | h | h <;> linarith
    · linarith [h2 h, h4 h']

/-- Area of the triangle `ABC`. -/
noncomputable def area3 (A B C : Pt) : ℝ := |cr A B A C| / 2

/-- Area of the quadrilateral `ABCD`, by its diagonals. -/
noncomputable def quad (A B C D : Pt) : ℝ := |cr A C B D| / 2

lemma two_scale {k a b c d : ℝ} (hk : 0 ≤ k) : twoSmall (k * a) (k * b) (k * c) (k * d) = k * twoSmall a b c d := by
  simp only [twoSmall, mul_min_of_nonneg _ _ hk, mul_add]

/-- The inequality when the angles at `A` and `B`, and the angles at `A` and `D`, have sum at least `180°`. -/
lemma good {A B C D A₁ B₁ C₁ D₁ : Pt} (h : Convex4 A B C D) (h1 : 0 ≤ cr D A A B * cr A B D C) (h2 : 0 ≤ cr D A A B * cr B C A D)
    (hA : A₁ ∈ segment ℝ A B) (hB : B₁ ∈ segment ℝ B C) (hC : C₁ ∈ segment ℝ C D) (hD : D₁ ∈ segment ℝ D A) :
    twoSmall (area3 A A₁ D₁) (area3 B B₁ A₁) (area3 C C₁ B₁) (area3 D D₁ C₁) ≤ quad A₁ B₁ C₁ D₁ := by
  obtain ⟨x, x0, x1, eA⟩ := seg_param hA
  obtain ⟨s, s0, s1, eB⟩ := seg_param hB
  obtain ⟨t, t0, t1, eC⟩ := seg_param hC
  obtain ⟨y, y0, y1, eD⟩ := seg_param hD
  have n := h.ne.2.2.2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = cr D A A B := ⟨_, rfl⟩
  rw [← hδ] at n h1 h2
  have d2 : 0 < δ * δ := mul_self_pos.2 n
  obtain ⟨p, hp⟩ : ∃ p, p = cr C D D A / δ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = cr A B B C / δ := ⟨_, rfl⟩
  have hp' : p * δ = cr C D D A := by rw [hp]; field_simp
  have hq' : q * δ = cr A B B C := by rw [hq]; field_simp
  have p1 : 1 ≤ p := by
    by_contra h; push Not at h
    have : cr B C A D = (p - 1) * δ := by rw [sub_mul, hp', hδ]; simp only [cr]; ring
    rw [this] at h2; nlinarith
  have q1 : 1 ≤ q := by
    by_contra h; push Not at h
    have : cr A B D C = (q - 1) * δ := by rw [sub_mul, hq', hδ]; simp only [cr]; ring
    rw [this] at h1; nlinarith
  have c0 : C 0 = A 0 + p * (B 0 - A 0) + q * (D 0 - A 0) := by
    apply mul_right_cancel₀ n
    have : (A 0 + p * (B 0 - A 0) + q * (D 0 - A 0)) * δ = A 0 * δ + (p * δ) * (B 0 - A 0) + (q * δ) * (D 0 - A 0) := by ring
    rw [this, hp', hq', hδ]; simp only [cr]; ring
  have c1 : C 1 = A 1 + p * (B 1 - A 1) + q * (D 1 - A 1) := by
    apply mul_right_cancel₀ n
    have : (A 1 + p * (B 1 - A 1) + q * (D 1 - A 1)) * δ = A 1 * δ + (p * δ) * (B 1 - A 1) + (q * δ) * (D 1 - A 1) := by ring
    rw [this, hp', hq', hδ]; simp only [cr]; ring
  have x1' : 0 ≤ 1 - x := by linarith
  have s1' : 0 ≤ 1 - s := by linarith
  have t1' : 0 ≤ 1 - t := by linarith
  have y1' : 0 ≤ 1 - y := by linarith
  have key := nums p1 q1 x0 x1 s0 s1 (by linarith : 0 ≤ 1 - t) (by linarith) (by linarith : 0 ≤ 1 - y) (by linarith)
  have k0 : 0 ≤ |δ| / 2 := by positivity
  have f1 : area3 A A₁ D₁ = |δ| / 2 * (x * (1 - y)) := by
    have : cr A A₁ A D₁ = δ * (x * (1 - y)) := by rw [hδ, eA, eD]; simp [cr]; ring
    rw [area3, this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x * (1 - y))]; ring
  have f2 : area3 B B₁ A₁ = |δ| / 2 * ((1 - x) * (s * q)) := by
    have : cr B B₁ B A₁ = δ * ((1 - x) * (s * q)) := by rw [hδ, eA, eB]; simp [cr]; rw [c0, c1]; ring
    rw [area3, this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - x) * (s * q))]; ring
  have f3 : area3 C C₁ B₁ = |δ| / 2 * ((p + q - 1) * ((1 - s) * (1 - (1 - t)))) := by
    have : cr C C₁ C B₁ = δ * ((p + q - 1) * ((1 - s) * (1 - (1 - t)))) := by rw [hδ, eC, eB]; simp [cr]; rw [c0, c1]; ring
    have h3 : 0 ≤ p + q - 1 := by linarith
    have h4 : 0 ≤ 1 - (1 - t) := by linarith
    rw [area3, this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p + q - 1) * ((1 - s) * (1 - (1 - t))))]; ring
  have f4 : area3 D D₁ C₁ = |δ| / 2 * ((1 - (1 - y)) * ((1 - t) * p)) := by
    have : cr D D₁ D C₁ = δ * ((1 - (1 - y)) * ((1 - t) * p)) := by rw [hδ, eD, eC]; simp [cr]; rw [c0, c1]; ring
    have h4 : 0 ≤ 1 - (1 - y) := by linarith
    rw [area3, this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - (1 - y)) * ((1 - t) * p))]; ring
  have f5 : cr A₁ C₁ B₁ D₁ = δ * ((1 + s * (p - 1) - x) * (1 - y) + s * q * x + mid p q s (1 - t) (1 - y)) := by
    rw [hδ, eA, eB, eC, eD, mid]; simp [cr]; rw [c0, c1]; ring
  rw [f1, f2, f3, f4, two_scale k0, quad, f5, abs_mul]
  have := mul_le_mul_of_nonneg_left key k0
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self ((1 + s * (p - 1) - x) * (1 - y) + s * q * x + mid p q s (1 - t) (1 - y))) k0
  linarith

lemma Convex4.rot {A B C D : Pt} (h : Convex4 A B C D) : Convex4 B C D A := by
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨b, c, d, a⟩
  · exact Or.inr ⟨b, c, d, a⟩

lemma quad_rot (A B C D : Pt) : quad B C D A = quad A B C D := by
  rw [quad, quad, show cr B D C A = cr A C B D by simp only [cr]; ring]

/-- The inequality `S ≤ S₁`. -/
lemma ineq {A B C D A₁ B₁ C₁ D₁ : Pt} (h : Convex4 A B C D)
    (hA : A₁ ∈ segment ℝ A B) (hB : B₁ ∈ segment ℝ B C) (hC : C₁ ∈ segment ℝ C D) (hD : D₁ ∈ segment ℝ D A) :
    twoSmall (area3 A A₁ D₁) (area3 B B₁ A₁) (area3 C C₁ B₁) (area3 D D₁ C₁) ≤ quad A₁ B₁ C₁ D₁ := by
  have r1 : cr C D B A = -cr A B D C := by simp only [cr]; ring
  have r2 : cr D A C B = -cr B C A D := by simp only [cr]; ring
  have g0 := @good A B C D A₁ B₁ C₁ D₁ h
  have g1 := @good B C D A B₁ C₁ D₁ A₁ h.rot
  have g2 := @good C D A B C₁ D₁ A₁ B₁ h.rot.rot
  have g3 := @good D A B C D₁ A₁ B₁ C₁ h.rot.rot.rot
  have q1 := quad_rot A₁ B₁ C₁ D₁
  have q2 := (quad_rot B₁ C₁ D₁ A₁).trans q1
  have q3 := (quad_rot C₁ D₁ A₁ B₁).trans q2
  have t1 := two_rot (area3 A A₁ D₁) (area3 B B₁ A₁) (area3 C C₁ B₁) (area3 D D₁ C₁)
  have t2 := (two_rot (area3 B B₁ A₁) (area3 C C₁ B₁) (area3 D D₁ C₁) (area3 A A₁ D₁)).trans t1
  have t3 := (two_rot (area3 C C₁ B₁) (area3 D D₁ C₁) (area3 A A₁ D₁) (area3 B B₁ A₁)).trans t2
  rw [q1, t1] at g1
  rw [q2, t2] at g2
  rw [q3, t3] at g3
  rw [r1] at g1 g2
  rw [r2] at g2 g3
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · rcases le_total 0 (cr A B D C) with hu | hu <;> rcases le_total 0 (cr B C A D) with hv | hv
    · exact g0 (by nlinarith) (by nlinarith) hA hB hC hD
    · exact g3 (by nlinarith) (by nlinarith) hD hA hB hC
    · exact g1 (by nlinarith) (by nlinarith) hB hC hD hA
    · exact g2 (by nlinarith) (by nlinarith) hC hD hA hB
  · rcases le_total 0 (cr A B D C) with hu | hu <;> rcases le_total 0 (cr B C A D) with hv | hv
    · exact g2 (by nlinarith) (by nlinarith) hC hD hA hB
    · exact g1 (by nlinarith) (by nlinarith) hB hC hD hA
    · exact g3 (by nlinarith) (by nlinarith) hD hA hB hC
    · exact g0 (by nlinarith) (by nlinarith) hA hB hC hD

lemma mk {P A B : Pt} (t : ℝ) (t0 : 0 < t) (t1 : t < 1) (h0 : P 0 = A 0 + t * (B 0 - A 0)) (h1 : P 1 = A 1 + t * (B 1 - A 1)) :
    P ∈ openSegment ℝ A B :=
  ⟨1 - t, t, by linarith, t0, by ring, pt_ext (by simp [h0]; ring) (by simp [h1]; ring)⟩

/-- No `k < 1` works, also when the four points are inside the sides. -/
lemma lower {k : ℝ} (hk : ∀ A B C D A₁ B₁ C₁ D₁ : Pt, Convex4 A B C D →
    A₁ ∈ openSegment ℝ A B → B₁ ∈ openSegment ℝ B C → C₁ ∈ openSegment ℝ C D → D₁ ∈ openSegment ℝ D A →
    twoSmall (area3 A A₁ D₁) (area3 B B₁ A₁) (area3 C C₁ B₁) (area3 D D₁ C₁) ≤ k * quad A₁ B₁ C₁ D₁) (k0 : 0 < k) : 1 ≤ k := by
  by_contra hk1; push Not at hk1
  obtain ⟨e, he⟩ : ∃ e, e = (1 - k) / 10 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; linarith
  have e1 : e < 1 / 10 := by rw [he]; linarith
  have h := hk !₂[0, -e] !₂[1, 0] !₂[0, 1] !₂[-1, 0] !₂[e, -e * (1 - e)] !₂[1 / 2, 1 / 2] !₂[-1 / 2, 1 / 2] !₂[-e, -e * (1 - e)]
    ?_ (mk e e0 (by linarith) (by simp) (by simp; ring)) (mk (1 / 2) (by norm_num) (by norm_num) (by simp; norm_num) (by simp))
    (mk (1 / 2) (by norm_num) (by norm_num) (by simp; norm_num) (by simp; norm_num))
    (mk (1 - e) (by linarith) (by linarith) (by simp; try ring) (by simp; try ring))
  · have a1 : area3 !₂[0, -e] !₂[e, -e * (1 - e)] !₂[-e, -e * (1 - e)] = e ^ 3 := by
      rw [area3, show cr !₂[0, -e] !₂[e, -e * (1 - e)] !₂[0, -e] !₂[-e, -e * (1 - e)] = 2 * e ^ 3 by simp [cr]; ring,
        abs_of_pos (by positivity)]; ring
    have p1 : 0 < (1 + e) * (1 - e) / 2 := by nlinarith
    have a2 : area3 !₂[1, 0] !₂[1 / 2, 1 / 2] !₂[e, -e * (1 - e)] = (1 + e) * (1 - e) / 4 := by
      rw [area3, show cr !₂[1, 0] !₂[1 / 2, 1 / 2] !₂[1, 0] !₂[e, -e * (1 - e)] = (1 + e) * (1 - e) / 2 by simp [cr]; ring,
        abs_of_pos p1]; ring
    have a3 : area3 !₂[0, 1] !₂[-1 / 2, 1 / 2] !₂[1 / 2, 1 / 2] = 1 / 4 := by
      rw [area3, show cr !₂[0, 1] !₂[-1 / 2, 1 / 2] !₂[0, 1] !₂[1 / 2, 1 / 2] = 1 / 2 by simp [cr]; norm_num,
        abs_of_pos (by norm_num)]; norm_num
    have a4 : area3 !₂[-1, 0] !₂[-e, -e * (1 - e)] !₂[-1 / 2, 1 / 2] = (1 + e) * (1 - e) / 4 := by
      rw [area3, show cr !₂[-1, 0] !₂[-e, -e * (1 - e)] !₂[-1, 0] !₂[-1 / 2, 1 / 2] = (1 + e) * (1 - e) / 2 by simp [cr]; ring,
        abs_of_pos p1]; ring
    have p2 : 0 < 1 / 2 + 2 * e + e ^ 2 - 2 * e ^ 3 := by nlinarith [mul_pos e0 e0, mul_pos e0 (mul_pos e0 e0)]
    have a5 : quad !₂[e, -e * (1 - e)] !₂[1 / 2, 1 / 2] !₂[-1 / 2, 1 / 2] !₂[-e, -e * (1 - e)] = (1 / 2 + 2 * e + e ^ 2 - 2 * e ^ 3) / 2 := by
      rw [quad, show cr !₂[e, -e * (1 - e)] !₂[-1 / 2, 1 / 2] !₂[1 / 2, 1 / 2] !₂[-e, -e * (1 - e)] = 1 / 2 + 2 * e + e ^ 2 - 2 * e ^ 3 by
        simp [cr]; ring, abs_of_pos p2]
    rw [a1, a2, a3, a4, a5] at h
    have e3 : 0 < e ^ 3 := by positivity
    have low : (1 + e) * (1 - e) / 4 ≤ twoSmall (e ^ 3) ((1 + e) * (1 - e) / 4) (1 / 4) ((1 + e) * (1 - e) / 4) := by
      simp only [twoSmall, le_min_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos e0 e0]
    have k1 : k = 1 - 10 * e := by rw [he]; ring
    rw [k1] at h
    have := low.trans h
    nlinarith [mul_pos e0 e0, mul_pos e0 e3]
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cr] <;> linarith

/-- **TST 2008, problem 6.** Let `ABCD` be a convex quadrilateral (either orientation) and let `A₁`, `B₁`, `C₁`, `D₁` be on its
sides `AB`, `BC`, `CD`, `DA`. Let `S` be the sum of the two smallest of the areas of the triangles `AA₁D₁`, `BB₁A₁`, `CC₁B₁`,
`DD₁C₁`, and let `S₁` be the area of `A₁B₁C₁D₁`. The smallest positive `k` such that always `k·S₁ ≥ S` is `k = 1`.

`twoSmall` is the smallest of the six sums of two of the four areas, so it is the sum of the two smallest ones. `area3` and
`quad` are areas: half the absolute value of the cross product of two sides, or of the two diagonals (`A₁B₁C₁D₁` has its
corners on the sides of a convex quadrilateral, so it is convex too, perhaps flat). The statement is proved for both readings
of "on a side": with the ends of the side (`segment`) and without them (`openSegment`). The answer is the same. -/
theorem tst2008_p6 :
    IsLeast {k : ℝ | 0 < k ∧ ∀ A B C D A₁ B₁ C₁ D₁ : Pt, Convex4 A B C D →
      A₁ ∈ segment ℝ A B → B₁ ∈ segment ℝ B C → C₁ ∈ segment ℝ C D → D₁ ∈ segment ℝ D A →
      twoSmall (area3 A A₁ D₁) (area3 B B₁ A₁) (area3 C C₁ B₁) (area3 D D₁ C₁) ≤ k * quad A₁ B₁ C₁ D₁} 1 ∧
    IsLeast {k : ℝ | 0 < k ∧ ∀ A B C D A₁ B₁ C₁ D₁ : Pt, Convex4 A B C D →
      A₁ ∈ openSegment ℝ A B → B₁ ∈ openSegment ℝ B C → C₁ ∈ openSegment ℝ C D → D₁ ∈ openSegment ℝ D A →
      twoSmall (area3 A A₁ D₁) (area3 B B₁ A₁) (area3 C C₁ B₁) (area3 D D₁ C₁) ≤ k * quad A₁ B₁ C₁ D₁} 1 := by
  have sub := fun P Q : Pt => openSegment_subset_segment ℝ P Q
  refine ⟨⟨⟨one_pos, fun A B C D A₁ B₁ C₁ D₁ h hA hB hC hD => by rw [one_mul]; exact ineq h hA hB hC hD⟩, ?_⟩,
    ⟨⟨one_pos, fun A B C D A₁ B₁ C₁ D₁ h hA hB hC hD => by
      rw [one_mul]; exact ineq h (sub _ _ hA) (sub _ _ hB) (sub _ _ hC) (sub _ _ hD)⟩, ?_⟩⟩
  · rintro k ⟨k0, hk⟩
    exact lower (fun A B C D A₁ B₁ C₁ D₁ h hA hB hC hD => hk A B C D A₁ B₁ C₁ D₁ h (sub _ _ hA) (sub _ _ hB) (sub _ _ hC) (sub _ _ hD)) k0
  · rintro k ⟨k0, hk⟩
    exact lower hk k0

#print axioms tst2008_p6
