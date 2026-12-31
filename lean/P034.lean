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

lemma core (A B C D E F H P Q R : Pt) (eB : B = !₂[0, 0]) (eC : C = !₂[1, 0]) (tri : cr A B A C ≠ 0)
    (hA : 0 < dot A B A C) (hB : 0 < dot B A B C) (hC : 0 < dot C A C B) (hs : dist A B ≠ dist A C)
    (hD : Foot D A B C) (hE : Foot E B C A) (hF : Foot F C A B)
    (hH1 : Perp A H B C) (hH2 : Perp B H C A)
    (hP : Foot P A E F) (hQ : Foot Q H E F) (hR1 : OnLine R D P) (hR2 : OnLine R Q H) :
    dist H Q = dist H R ∧ H ≠ R := by
  obtain ⟨p, q, rfl⟩ := pt_eq A
  obtain ⟨d0, d1, rfl⟩ := pt_eq D
  obtain ⟨e0, e1, rfl⟩ := pt_eq E
  obtain ⟨f0, f1, rfl⟩ := pt_eq F
  obtain ⟨h0, h, rfl⟩ := pt_eq H
  obtain ⟨p0, p1, rfl⟩ := pt_eq P
  obtain ⟨q0, q1, rfl⟩ := pt_eq Q
  obtain ⟨r0, r1, rfl⟩ := pt_eq R
  subst eB eC
  have hs' : (p : ℝ) ^ 2 ≠ (p - 1) ^ 2 := by
    intro h'; apply hs; rw [dist_eq_iff]; simp; exact h'
  clear hs
  simp [Foot, OnLine, Perp, cr, dot] at *
  obtain ⟨rfl, hD⟩ := hD
  obtain rfl : d0 = p := by linarith
  obtain rfl : h0 = d0 := by linarith
  have hq : q ≠ 0 := by rintro rfl; apply tri; ring
  have hh : h * q - h0 * (1 - h0) = 0 := by linarith
  have a0 : 0 < h0 ^ 2 + q ^ 2 - h0 := by linarith
  have a1 : 0 < 1 - h0 := by linarith
  have hh0 : h ≠ 0 := by rintro rfl; have := mul_pos hB a1; linarith
  have n1 : 0 < h0 ^ 2 + q ^ 2 := by positivity
  have n2 : 0 < (1 - h0) ^ 2 + q ^ 2 := by positivity
  obtain ⟨w1, hw1⟩ : ∃ w, w = 1 / (h0 ^ 2 + q ^ 2) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w, w = 1 / ((1 - h0) ^ 2 + q ^ 2) := ⟨_, rfl⟩
  have w1p : 0 < w1 := by rw [hw1]; positivity
  have w2p : 0 < w2 := by rw [hw2]; positivity
  rw [eq_div_iff n1.ne'] at hw1
  rw [eq_div_iff n2.ne'] at hw2
  obtain ⟨E1, E2⟩ := hE
  obtain ⟨F1, F2⟩ := hF
  have g1 : e0 = 1 - (1 - h0) ^ 2 * w2 := by
    apply mul_left_cancel₀ n2.ne'; linear_combination (h0 - 1) * E2 - q * E1 + (1 - h0) ^ 2 * hw2
  have g2 : e1 = (1 - h0) * w2 * q := by
    apply mul_left_cancel₀ n2.ne'; linear_combination q * E2 + (h0 - 1) * E1 - (1 - h0) * q * hw2
  have g3 : f0 = h0 ^ 2 * w1 := by
    apply mul_left_cancel₀ n1.ne'; linear_combination (-h0) * F2 + q * F1 - h0 ^ 2 * hw1
  have g4 : f1 = h0 * q * w1 := by
    apply mul_left_cancel₀ n1.ne'; linear_combination (-q) * F2 - h0 * F1 - h0 * q * hw1
  have hw1 : w1 * (h0 ^ 2 + q ^ 2) - 1 = 0 := by linarith
  have hw2 : w2 * ((1 - h0) ^ 2 + q ^ 2) - 1 = 0 := by linarith
  -- a vector `n` perpendicular to `EF`
  obtain ⟨m0, hm0⟩ : ∃ m, m = q * (2 * h0 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = q ^ 2 - h0 ^ 2 + h0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = w1 * w2 * (h0 ^ 2 + q ^ 2 - h0) := ⟨_, rfl⟩
  have k0 : k ≠ 0 := by rw [hk]; positivity
  have s0 : e0 - f0 - k * m1 = 0 := by
    rw [g1, g3, hk, hm1]
    linear_combination (w2*h0^2 - 2*w2*h0 + w2 - 1)*hw1 + (-w1*q^2)*hw2
  have s1 : e1 - f1 + k * m0 = 0 := by
    rw [g2, g4, hk, hm0]
    linear_combination (w2*h0*q - w2*q)*hw1 + (w1*h0*q)*hw2
  have m00 : m0 ≠ 0 := by
    rw [hm0]; refine mul_ne_zero hq fun h' => hs' ?_
    linear_combination h'
  have nn : 0 < m0 ^ 2 + m1 ^ 2 := by positivity
  have t1 : q * ((h0 - f0) * m0 + (h - f1) * m1) + h * ((h0 - f0) * m0 + (q - f1) * m1) = 0 := by
    rw [g3, g4, hm0, hm1]
    linear_combination (-h*h0*q - h0*q^2)*hw1 + (2*q^2)*hh
  have t2 : (h0 - f0) * m0 + (q - f1) * m1 = q * (h0 ^ 2 + q ^ 2 - h0) := by
    rw [g3, g4, hm0, hm1]
    linear_combination (-h0*q)*hw1
  obtain ⟨P1, P2⟩ := hP
  obtain ⟨Q1, Q2⟩ := hQ
  have u1 : (p0 - f0) * m0 + (p1 - f1) * m1 = 0 := by
    apply mul_left_cancel₀ k0
    linear_combination (-1) * P1 - (p1 - f1) * s0 + (p0 - f0) * s1
  have u2 : (p0 - h0) * m1 - (p1 - q) * m0 = 0 := by
    apply mul_left_cancel₀ k0
    linear_combination (-1) * P2 - (p0 - h0) * s0 - (p1 - q) * s1
  have v1 : (q0 - f0) * m0 + (q1 - f1) * m1 = 0 := by
    apply mul_left_cancel₀ k0
    linear_combination (-1) * Q1 - (q1 - f1) * s0 + (q0 - f0) * s1
  have v2 : (q0 - h0) * m1 - (q1 - h) * m0 = 0 := by
    apply mul_left_cancel₀ k0
    linear_combination (-1) * Q2 - (q0 - h0) * s0 - (q1 - h) * s1
  -- `P = A - α n`, `Q = H - β n`
  obtain ⟨α, ha⟩ : ∃ α, α = ((h0 - f0) * m0 + (q - f1) * m1) / (m0 ^ 2 + m1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨β, hb⟩ : ∃ β, β = ((h0 - f0) * m0 + (h - f1) * m1) / (m0 ^ 2 + m1 ^ 2) := ⟨_, rfl⟩
  rw [eq_div_iff nn.ne'] at ha hb
  have α0 : α ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hq a0.ne' (by linarith)
  have rel : q * β + h * α = 0 := by
    apply mul_left_cancel₀ nn.ne'; linear_combination t1 + q * hb + h * ha
  have β0 : β ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hh0 α0 (by linarith)
  have x0 : p0 = h0 - α * m0 := by
    apply mul_left_cancel₀ nn.ne'; linear_combination m0 * u1 + m1 * u2 + m0 * ha
  have x1 : p1 = q - α * m1 := by
    apply mul_left_cancel₀ nn.ne'; linear_combination m1 * u1 - m0 * u2 + m1 * ha
  have y0 : q0 = h0 - β * m0 := by
    apply mul_left_cancel₀ nn.ne'; linear_combination m0 * v1 + m1 * v2 + m0 * hb
  have y1 : q1 = h - β * m1 := by
    apply mul_left_cancel₀ nn.ne'; linear_combination m1 * v1 - m0 * v2 + m1 * hb
  subst x0 x1 y0 y1
  -- `R = H + β n`
  have z1 : (r0 - h0) * m1 - (r1 - h) * m0 = 0 := by
    apply mul_left_cancel₀ β0; linear_combination (-1) * hR2
  obtain ⟨c, hc⟩ : ∃ c, c = (r0 - h0) / m0 := ⟨_, rfl⟩
  rw [eq_div_iff m00] at hc
  have z2 : r1 = h + c * m1 := by
    apply mul_left_cancel₀ m00; linear_combination (-1) * z1 - m1 * hc
  have z3 : r0 = h0 + c * m0 := by linarith
  subst z2 z3
  have cb : c = β := by
    have : q * m0 * (c - β) = 0 := by linear_combination (-1) * hR1 - m0 * rel
    linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero hq m00)]
  subst cb
  exact ⟨by rw [dist_eq_iff]; simp, fun h' _ => mul_ne_zero β0 m00 (by linarith)⟩

/-- USA TST 2011 Problem 1.
`ABC` is an acute scalene triangle, `D`, `E`, `F` are the feet of its altitudes, `H` is the orthocenter, `P` and `Q`
are the feet of the perpendiculars from `A` and `H` to line `EF`, and `R` is on lines `DP` and `QH`.
Then `HQ / HR = 1` (and `H ≠ R`, so the quotient is genuine). -/
theorem tst2011_p1 (A B C D E F H P Q R : Pt) (tri : cr A B A C ≠ 0)
    (hA : ∠ B A C < Real.pi / 2) (hB : ∠ A B C < Real.pi / 2) (hC : ∠ A C B < Real.pi / 2)
    (s1 : dist A B ≠ dist A C) (s2 : dist A B ≠ dist B C) (s3 : dist A C ≠ dist B C)
    (hD : Foot D A B C) (hE : Foot E B C A) (hF : Foot F C A B)
    (hH1 : Perp A H B C) (hH2 : Perp B H C A) (hH3 : Perp C H A B)
    (hP : Foot P A E F) (hQ : Foot Q H E F) (hR1 : OnLine R D P) (hR2 : OnLine R Q H) :
    dist H Q / dist H R = 1 ∧ H ≠ R := by
  rw [ang_acute] at hA hB hC
  have a3 : B ≠ C := by rintro rfl; apply tri; simp only [cr]; ring
  obtain ⟨T, k, hT, eB, eC⟩ := frame B C a3
  have := core (T A) (T B) (T C) (T D) (T E) (T F) (T H) (T P) (T Q) (T R) eB eC ((hT.cr_ne ..).2 tri)
    ((hT.dot_pos ..).2 hA) ((hT.dot_pos ..).2 hB) ((hT.dot_pos ..).2 hC) (by rwa [Ne, hT.dist])
    ((hT.foot ..).2 hD) ((hT.foot ..).2 hE) ((hT.foot ..).2 hF) ((hT.perp ..).2 hH1) ((hT.perp ..).2 hH2)
    ((hT.foot ..).2 hP) ((hT.foot ..).2 hQ) ((hT.onLine ..).2 hR1) ((hT.onLine ..).2 hR2)
  rw [hT.dist, Ne, hT.inj] at this
  exact ⟨by rw [this.1, div_self (dist_ne_zero.2 this.2)], this.2⟩

#print axioms tst2011_p1
