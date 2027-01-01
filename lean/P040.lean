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

lemma foot_ex (P A B : Pt) (hne : A ≠ B) : ∃ F, Foot F P A B := by
  have hd : 0 < dot A B A B := by have := pow_pos (dist_pos.2 hne) 2; rw [dist_sq] at this; simp only [dot]; linarith
  refine ⟨!₂[A 0 + dot A B A P / dot A B A B * (B 0 - A 0), A 1 + dot A B A P / dot A B A B * (B 1 - A 1)], ?_, ?_⟩
  · simp [OnLine, cr]; ring
  · have k : dot A B A P / dot A B A B * dot A B A B = dot A B A P := div_mul_cancel₀ _ hd.ne'
    generalize dot A B A P / dot A B A B = t at *
    simp only [Perp, dot, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linear_combination k

/-- Every triangle has an incenter. -/
lemma inc_exists {A B C : Pt} (h : cr A B A C ≠ 0) : ∃ I D E F, Incircle I D E F A B C := by
  have n1 := ne_of_cr h
  have n2 := ne_of_cr (by rwa [(cr_perm A B C).1] : cr B C B A ≠ 0)
  have a0 := dist_pos.2 n2.1.symm
  have b0 := dist_pos.2 n1.2
  have c0 := dist_pos.2 n1.1.symm
  obtain ⟨a, ha⟩ : ∃ a, a = dist B C := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = dist C A := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = dist A B := ⟨_, rfl⟩
  rw [← ha] at a0; rw [← hb] at b0; rw [← hc] at c0
  obtain ⟨I, hI⟩ : ∃ I : Pt, I = !₂[(a * A 0 + b * B 0 + c * C 0) / (a + b + c), (a * A 1 + b * B 1 + c * C 1) / (a + b + c)] := ⟨_, rfl⟩
  have s0 : 0 < a + b + c := by positivity
  have e1 : cr A B A I = c / (a + b + c) * cr A B A C := by
    rw [hI]; simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have e2 : cr B C B I = a / (a + b + c) * cr A B A C := by
    rw [hI]; simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have e3 : cr C A C I = b / (a + b + c) * cr A B A C := by
    rw [hI]; simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  have sq := mul_self_pos.2 h
  obtain ⟨D, hD⟩ := foot_ex I B C n2.1.symm
  obtain ⟨E, hE⟩ := foot_ex I C A n1.2
  obtain ⟨F, hF⟩ := foot_ex I A B n1.1.symm
  have dd : ∀ x : ℝ, 0 < x → |x / (a + b + c) * cr A B A C| / x = |cr A B A C| / (a + b + c) := by
    intro x hx; rw [abs_mul, abs_of_pos (by positivity)]; field_simp
  have f1 : dist I D = |cr A B A C| / (a + b + c) := by rw [foot_dist n2.1.symm hD, e2, ← ha, dd _ a0]
  have f2 : dist I E = |cr A B A C| / (a + b + c) := by rw [foot_dist n1.2 hE, e3, ← hb, dd _ b0]
  have f3 : dist I F = |cr A B A C| / (a + b + c) := by rw [foot_dist n1.1.symm hF, e1, ← hc, dd _ c0]
  refine ⟨I, D, E, F, ⟨?_, ?_, ?_⟩, hD, hE, hF, f1.trans f2.symm, f2.trans f3.symm⟩
  · rw [e1, mul_assoc]; positivity
  · rw [e2, (cr_perm A B C).1, mul_assoc]; positivity
  · rw [e3, (cr_perm A B C).2.1, mul_assoc]; positivity

/-- Every triangle has a circumcenter. -/
lemma circ_exists {A B C : Pt} (h : cr A B A C ≠ 0) : ∃ Z, dist Z A = dist Z B ∧ dist Z A = dist Z C := by
  obtain ⟨S, hS⟩ : ∃ S, S = cr A B A C := ⟨_, rfl⟩
  rw [← hS] at h
  refine ⟨!₂[A 0 + (dot A B A B * (C 1 - A 1) - dot A C A C * (B 1 - A 1)) / (2 * S),
    A 1 + (dot A C A C * (B 0 - A 0) - dot A B A B * (C 0 - A 0)) / (2 * S)], ?_, ?_⟩ <;>
  · rw [dist_eq_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; rw [hS]; simp only [dot, cr]; ring

/-- A similarity keeps the relation `M = I + s (I - P)`. -/
lemma Sim.aff {T : Pt → Pt} {k : ℝ} (h : Sim T k) (M I P : Pt) (s : ℝ) :
    (T M 0 = T I 0 + s * (T I 0 - T P 0) ∧ T M 1 = T I 1 + s * (T I 1 - T P 1)) ↔
      (M 0 = I 0 + s * (I 0 - P 0) ∧ M 1 = I 1 + s * (I 1 - P 1)) := by
  have e1 := h.dot I M I M
  have e2 := h.dot I M P I
  have e3 := h.dot P I P I
  have key : ∀ M I P : Pt, (M 0 = I 0 + s * (I 0 - P 0) ∧ M 1 = I 1 + s * (I 1 - P 1)) ↔
      _root_.dot I M I M - 2 * s * _root_.dot I M P I + s ^ 2 * _root_.dot P I P I = 0 := by
    intro M I P
    have : _root_.dot I M I M - 2 * s * _root_.dot I M P I + s ^ 2 * _root_.dot P I P I =
        (M 0 - (I 0 + s * (I 0 - P 0))) ^ 2 + (M 1 - (I 1 + s * (I 1 - P 1))) ^ 2 := by simp only [_root_.dot]; ring
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
    · intro h
      have h1 : M 0 - (I 0 + s * (I 0 - P 0)) = 0 := by nlinarith [sq_nonneg (M 0 - (I 0 + s * (I 0 - P 0))), sq_nonneg (M 1 - (I 1 + s * (I 1 - P 1)))]
      have h2 : M 1 - (I 1 + s * (I 1 - P 1)) = 0 := by nlinarith [sq_nonneg (M 0 - (I 0 + s * (I 0 - P 0))), sq_nonneg (M 1 - (I 1 + s * (I 1 - P 1)))]
      constructor <;> linarith
  rw [key, key, e1, e2, e3, show k * _root_.dot I M I M - 2 * s * (k * _root_.dot I M P I) + s ^ 2 * (k * _root_.dot P I P I)
    = k * (_root_.dot I M I M - 2 * s * _root_.dot I M P I + s ^ 2 * _root_.dot P I P I) by ring]
  constructor
  · intro h2; exact (mul_eq_zero.1 h2).resolve_left h.pos.ne'
  · intro h2; rw [h2, mul_zero]

/-- The second coordinate `z` of the center of the circle through `(0,0)`, `(1,0)` and the third corner. -/
lemma circ_z {v r W z p0 p1 : ℝ} (hW : W = v * (1 - v) - r ^ 2) (W0 : W ≠ 0) (v0 : 0 < v) (v1 : v < 1)
    (h0 : p0 = (v ^ 2 - r ^ 2) * (1 - v) / W) (h1 : p1 = 2 * r * v * (1 - v) / W)
    (q : (1 / 2 - p0) ^ 2 + (z - p1) ^ 2 = 1 / 4 + z ^ 2) : 4 * r * W * z = r ^ 2 - W ^ 2 := by
  have k0 : W * p0 = (v ^ 2 - r ^ 2) * (1 - v) := by rw [h0]; field_simp
  have k1 : W * p1 = 2 * r * v * (1 - v) := by rw [h1]; field_simp
  have v2 : v * (1 - v) ≠ 0 := (mul_pos v0 (by linarith)).ne'
  apply mul_left_cancel₀ v2
  clear h0 h1
  subst hW
  linear_combination (-(v * (1 - v) - r ^ 2) ^ 2) * q + ((v * (1 - v) - r ^ 2) * p0 + (v ^ 2 - r ^ 2) * (1 - v) - (v * (1 - v) - r ^ 2)) * k0
    + ((v * (1 - v) - r ^ 2) * p1 + 2 * r * v * (1 - v) - 2 * z * (v * (1 - v) - r ^ 2)) * k1

/-- The bisector from `P` meets the circle `PBD` again in the middle `M` of the arc `BD`, and `MB = MD = MI`. -/
lemma arc {P B D I X Y Z : Pt} (h : Incircle I X Y Z P B D) : ∃ (M : Pt) (s : ℝ), 0 < s ∧ M 0 = I 0 + s * (I 0 - P 0) ∧
    M 1 = I 1 + s * (I 1 - P 1) ∧ dist M B = dist M D ∧ dist M B = dist M I ∧
    ∀ Q, dist Q P = dist Q B → dist Q P = dist Q D → dist Q P = dist Q M := by
  have hne : B ≠ D := by rintro rfl; have := h.1.2.1; simp [cr] at this
  obtain ⟨T, k, hT, eB, eD⟩ := frame B D hne
  obtain ⟨v, r, v0, v1, r0, W0, hI, -, hP, -, -⟩ := inc_frame eB eD ((hT.incircle ..).2 h).rot
  obtain ⟨W, hW⟩ : ∃ W, W = v * (1 - v) - r ^ 2 := ⟨_, rfl⟩
  rw [← hW] at W0 hP
  obtain ⟨M, hM⟩ := hT.sur !₂[1 / 2, (v ^ 2 + r ^ 2 - v) / (2 * r)]
  have r2 : 0 < r ^ 2 := by positivity
  have af := (hT.aff M I P (W / (2 * r ^ 2))).1 (by
    rw [hM, hI, hP]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> field_simp <;> rw [hW] <;> ring)
  refine ⟨M, W / (2 * r ^ 2), by positivity, af.1, af.2, ?_, ?_, ?_⟩
  · rw [← hT.dist, dist_eq_iff, hM, eB, eD]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rw [← hT.dist, dist_eq_iff, hM, eB, hI]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  · intro Q q1 q2
    rw [← hT.dist, dist_eq_iff, hP] at q1 q2 ⊢
    rw [eB] at q1; rw [eD] at q2; rw [hM]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
    have q3 : T Q 0 = 1 / 2 := by linarith
    have hz := circ_z (z := T Q 1) hW W0.ne' v0 v1 rfl rfl (by rw [q3] at q1; linarith)
    rw [q1, q3]
    have : T Q 1 = (r ^ 2 - W ^ 2) / (4 * r * W) := by field_simp; linear_combination hz
    rw [this, show (v ^ 2 + r ^ 2 - v) = -W by rw [hW]; ring]; field_simp; ring

/-- The same point `M` found from its properties: `MB = MD`, on the circle `PBD`, on the other side of `BD` than `P`. -/
lemma arc_unique {P B D I X Y Z O Q : Pt} (h : Incircle I X Y Z P B D) (h1 : dist O B = dist O D) (q1 : dist Q P = dist Q B)
    (q2 : dist Q P = dist Q D) (q3 : dist Q P = dist Q O) (hs : cr B D B P * cr B D B O < 0) :
    dist O I = dist O B ∧ ∃ s : ℝ, 0 < s ∧ O 0 - I 0 = s * (O 0 - P 0) ∧ O 1 - I 1 = s * (O 1 - P 1) := by
  have hne : B ≠ D := by rintro rfl; have := h.1.2.1; simp [cr] at this
  obtain ⟨T, k, hT, eB, eD⟩ := frame B D hne
  obtain ⟨v, r, v0, v1, r0, W0, hI, -, hP, -, -⟩ := inc_frame eB eD ((hT.incircle ..).2 h).rot
  obtain ⟨W, hW⟩ : ∃ W, W = v * (1 - v) - r ^ 2 := ⟨_, rfl⟩
  rw [← hW] at W0 hP
  have r2 : 0 < r ^ 2 := by positivity
  rw [← hT.dist, dist_eq_iff, eB, eD] at h1
  rw [← hT.dist, dist_eq_iff, eB, hP] at q1
  rw [← hT.dist, dist_eq_iff, eD, hP] at q2
  rw [← hT.dist, dist_eq_iff, hP] at q3
  rw [← hT.opp, eB, eD, hP] at hs
  simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one] at *
  have o0 : T O 0 = 1 / 2 := by linarith
  have z0 : T Q 0 = 1 / 2 := by linarith
  have hz := circ_z (z := T Q 1) hW W0.ne' v0 v1 rfl rfl (by rw [z0] at q1; linarith)
  have hc : (2 * r * T O 1 + W) * (2 * W * T O 1 - r) = 0 := by
    rw [q1, z0, o0] at q3
    linear_combination (2 * T O 1) * hz - 4 * r * W * q3
  have o1 : T O 1 = (v ^ 2 + r ^ 2 - v) / (2 * r) := by
    rcases mul_eq_zero.1 hc with h | h
    · field_simp; rw [hW] at h; linarith
    · exfalso
      have : T O 1 = r / (2 * W) := by field_simp; linarith
      rw [this] at hs
      have v2 : 0 < v * (1 - v) := mul_pos v0 (by linarith)
      have : 0 < r ^ 2 * (v * (1 - v)) / W ^ 2 := by positivity
      apply absurd hs (not_lt.2 _)
      refine this.le.trans (le_of_eq ?_)
      field_simp; ring
  have af := (hT.aff O I P (W / (2 * r ^ 2))).1 (by
    rw [o0, o1, hI, hP]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> field_simp <;> rw [hW] <;> ring)
  have s0 : 0 < W / (2 * r ^ 2) := by positivity
  generalize W / (2 * r ^ 2) = s at *
  refine ⟨?_, s / (1 + s), by positivity, ?_, ?_⟩
  · rw [← hT.dist, dist_eq_iff, eB, hI, o0, o1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  · field_simp; linear_combination af.1
  · field_simp; linear_combination af.2


lemma vec_eq {X Y : Pt} {P : Pt} {s t : ℝ} (hd : dist Y P ≠ 0) (s0 : 0 < s) (t0 : 0 < t)
    (h0 : Y 0 - X 0 = s * (Y 0 - P 0)) (h1 : Y 1 - X 1 = s * (Y 1 - P 1)) {Z : Pt}
    (k0 : Y 0 - Z 0 = t * (Y 0 - P 0)) (k1 : Y 1 - Z 1 = t * (Y 1 - P 1)) (h : dist Y X = dist Y Z) : X = Z := by
  rw [dist_eq_iff, h0, h1, k0, k1] at h
  have hp : (Y 0 - P 0) ^ 2 + (Y 1 - P 1) ^ 2 ≠ 0 := by rw [← dist_sq]; exact pow_ne_zero 2 hd
  have : s ^ 2 = t ^ 2 := by apply mul_right_cancel₀ hp; linear_combination h
  have : s = t := (pow_left_inj₀ s0.le t0.le two_ne_zero).1 this
  subst this
  apply pt_ext <;> linarith

set_option maxHeartbeats 1000000 in
lemma core (A B C O Q D E P F : Pt) (eF : F = !₂[0, 0]) (eB : B = !₂[1, 0]) (tri : cr A B A C ≠ 0)
    (hB : 0 < dot B A B C) (hC : 0 < dot C A C B)
    (q1 : dist Q B = dist Q C) (q2 : dist Q B = dist Q A) (q3 : dist Q B = dist Q P)
    (o1 : dist O B = dist O C) (o2 : dist O B = dist O D) (o3 : dist O B = dist O E)
    (hE : E ∈ segment ℝ A B) (hE1 : E ≠ A) (hE2 : E ≠ B) (hD : D ∈ segment ℝ A C) (hD1 : D ≠ A) (hD2 : D ≠ C)
    (f1 : OnLine F B D) (f2 : OnLine F C E) (hP : 0 < cr B C B P * cr B C B A) :
    O ≠ P ∧ (OnLine F O P ↔ ∃ I, (∃ X Y Z, Incircle I X Y Z P B D) ∧ ∃ X Y Z, Incircle I X Y Z P C E) := by
  obtain ⟨e, e0, e1, hE⟩ := seg_param hE
  obtain ⟨d, d0, d1, hD⟩ := seg_param hD
  have e0 : 0 < e := lt_of_le_of_ne e0 (by rintro rfl; apply hE1; rw [hE]; apply pt_ext <;> simp)
  have d0 : 0 < d := lt_of_le_of_ne d0 (by rintro rfl; apply hD1; rw [hD]; apply pt_ext <;> simp)
  have e1 : e < 1 := lt_of_le_of_ne e1 (by rintro rfl; apply hE2; rw [hE]; apply pt_ext <;> simp)
  have d1 : d < 1 := lt_of_le_of_ne d1 (by rintro rfl; apply hD2; rw [hD]; apply pt_ext <;> simp)
  obtain ⟨x, hx⟩ : ∃ x, x = e / (1 - e) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = d / (1 - d) := ⟨_, rfl⟩
  have e2 : 0 < 1 - e := by linarith
  have d2 : 0 < 1 - d := by linarith
  have x0 : 0 < x := by rw [hx]; positivity
  have y0 : 0 < y := by rw [hy]; positivity
  have ex : e = x / (1 + x) := by rw [hx]; field_simp; ring
  have dy : d = y / (1 + y) := by rw [hy]; field_simp; ring
  subst ex dy
  clear hx hy hE1 hE2 hD1 hD2
  obtain ⟨u, hu⟩ : ∃ u, u = x / (1 + x) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = y / (1 + y) := ⟨_, rfl⟩
  rw [← hu] at hE; rw [← ht] at hD
  have u1 : u * (1 + x) = x := by rw [hu]; field_simp
  have t1 : t * (1 + y) = y := by rw [ht]; field_simp
  clear hu ht e0 e1 d0 d1 e2 d2
  obtain ⟨p, q, rfl⟩ := pt_eq C
  obtain ⟨a0, a1, rfl⟩ := pt_eq A
  subst eF eB
  rw [hD] at f1; rw [hE] at f2
  simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at f1 f2 tri
  have A1 : a1 = -(y * q) := by linear_combination (1 + y) * f1 - (q - a1) * t1
  subst A1
  have q0 : q ≠ 0 := by rintro rfl; apply tri; ring
  have A0 : a0 = -(x + y * p) := by
    apply mul_left_cancel₀ q0; linear_combination (-(1 + x)) * f2 - q * (1 - a0 - p * y) * u1
  subst A0
  obtain ⟨k, hk⟩ : ∃ k, k = x / (1 + y) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ k, k = y / (1 + x) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have j0 : 0 < j := by rw [hj]; positivity
  have k1 : k * (1 + y) = x := by rw [hk]; field_simp
  have j1 : j * (1 + x) = y := by rw [hj]; field_simp
  clear hk hj
  have D' : D = !₂[-k, 0] := by
    rw [hD]; apply pt_ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · apply mul_left_cancel₀ (by positivity : 1 + y ≠ 0); linear_combination (p + x + y * p) * t1 + k1
    · apply mul_left_cancel₀ (by positivity : 1 + y ≠ 0); linear_combination (q + y * q) * t1
  have E' : E = !₂[-(j * p), -(j * q)] := by
    rw [hE]; apply pt_ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · apply mul_left_cancel₀ (by positivity : 1 + x ≠ 0); linear_combination (1 + x + y * p) * u1 + p * j1
    · apply mul_left_cancel₀ (by positivity : 1 + x ≠ 0); linear_combination (y * q) * u1 + q * j1
  subst D' E'
  clear hD hE f1 f2 u1 t1 u t
  obtain ⟨n, hn⟩ : ∃ n, n = p ^ 2 + q ^ 2 := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; positivity
  -- the center `O = b B + c C`
  obtain ⟨c, hc⟩ : ∃ c, c = O 1 / q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = O 0 - p * c := ⟨_, rfl⟩
  have O1 : O 1 = q * c := by rw [hc]; field_simp
  have O0 : O 0 = b + p * c := by rw [hb]; ring
  have hO : O = !₂[b + p * c, q * c] := pt_ext (by simpa using O0) (by simpa using O1)
  clear hc hb O1 O0
  subst hO
  rw [dist_eq_iff] at o1 o2 o3 q1 q2 q3
  simp only [cr, dot, Matrix.cons_val_zero, Matrix.cons_val_one] at o1 o2 o3 q1 q2 q3 hB hC hP
  have w0 : 2 * (b + p * c) = 1 - k := by
    apply mul_left_cancel₀ (by positivity : 1 + k ≠ 0); linear_combination -o2
  have w1 : 2 * (b * p + c * n) = n * (1 - j) := by
    apply mul_left_cancel₀ (by positivity : 1 + j ≠ 0); linear_combination (1)*o1 + (-1)*o3 + (2*c*j + j^2 + 2*c - 1)*hn
  have kj : k = j * n := by linear_combination (1)*o1 + (1)*w0 + (-1)*w1 + (2*c - 1)*hn
  have w2 : 2 * (b * p + c * n) = n - k := by linear_combination w1 + kj
  have c0 : 0 < c := by
    have : 0 < (1 + y) * (2 * q ^ 2) * c := by
      refine lt_of_lt_of_eq hC ?_
      linear_combination (-p + 1)*k1 + (-y - 1)*w2 + (p*y + p)*w0 + (2*c*y + 2*c - y - 1)*hn
    exact pos_of_mul_pos_right this (by positivity)
  have b0 : 0 < b := by
    have : 0 < (1 + x) * (2 * q ^ 2) * b := by
      have h2 := mul_pos hB n0
      refine lt_of_lt_of_eq h2 ?_
      linear_combination (-p*n + n^2)*j1 + (p*x + p)*w2 + (-n*x - n)*w0 + (2*b*x + n*y + 2*b)*hn + (-p*x + n*x - p + n)*kj
    exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨N, hN⟩ : ∃ N, N = (b + p * c) ^ 2 + (q * c) ^ 2 := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = 1 - 2 * Q 0 := ⟨_, rfl⟩
  have m1 : m = n - 2 * (p * Q 0 + q * Q 1) := by linear_combination (1)*hm + (1)*q1 + (-1)*hn
  have m2 : m * (1 + x + y) = x^2 + x + 2*x*y*p + y^2*n + y*n := by
    linear_combination (x + y + 1)*hm + (y)*q1 + (1)*q2 + (-y^2 - y)*hn
  have dx : x * (1 - j * k) = k * (1 + j) := by linear_combination -k1 - k * j1
  have dy : y * (1 - j * k) = j * (1 + k) := by linear_combination -j1 - j * k1
  have m3 : m * (1 - j * k) = 2 * k * (1 + p * j) := by
    apply mul_right_cancel₀ (by positivity : (1 + j) * (1 + k) ≠ 0)
    linear_combination (k^2*j^2 - 2*k*j + 1)*m2 + (-2*y*p*k*j + m*k*j - x*k*j + 2*y*p - m + x + k + 1)*dx + (-y*n*k*j + m*k*j + 2*p*k*j + y*n + 2*p*k + n*j - m + n)*dy + (-k*j - k - j - 1)*kj
  have dj : 0 < 1 - j * k := pos_of_mul_pos_right (by rw [dx]; positivity) x0.le
  -- the point `K` of the line `OF` with `FO · FK = k` is on the circle `ABC`
  have key : k ^ 2 + 2 * k * ((b + p * c) * Q 0 + q * c * Q 1) = m * N := by
    have key0 : (1-j*k)*(k+b+c*n)-(1+p*j)*(b+c*n+k*(b+c)) = 0 := by
      linear_combination (-1/2*n*j - 1/2*k*j)*w0 + (-1/2*k*j - 1/2*j)*w2 + (-b - c + 1)*kj
    apply mul_left_cancel₀ dj.ne'; rw [hN]
    linear_combination (k)*key0 + (-1/2*c*n - 1/2*b*k - 1/2*c*k - 1/2*b)*m3 + (-b*j*k^2 + b*k)*hm + (-c*j*k^2 + c*k)*m1 + (1/2*b*j*k*m - 1/2*b*m)*w0 + (1/2*c*j*k*m - 1/2*c*m)*w2 + (-c^2*j*k*m + c^2*m)*hn
  have pow : N - 2 * (b + c) * ((b + p * c) * Q 0 + q * c * Q 1) - m * (b + c) ^ 2 = -(b * c * ((p - 1) ^ 2 + q ^ 2)) := by
    rw [hN]
    linear_combination (-b^2 - b*c)*hm + (-b*c - c^2)*m1 + (-b*c - c^2)*hn
  have big : k < m * (b + c) := by
    have h1 : (N + k * (b + c)) * (k - m * (b + c)) < 0 := by
      have h2 : 0 < k * (b * c * ((p - 1) ^ 2 + q ^ 2)) := by positivity
      have : (N + k * (b + c)) * (k - m * (b + c)) = -(k * (b * c * ((p - 1) ^ 2 + q ^ 2))) := by
        linear_combination k * pow + (b + c) * key
      rw [this]; linarith
    have h3 : 0 < N + k * (b + c) := by positivity
    by_contra h
    have : 0 ≤ (N + k * (b + c)) * (k - m * (b + c)) := mul_nonneg h3.le (by linarith)
    linarith
  have tl : ∀ t, P 0 = t * (b + p * c) → P 1 = t * (q * c) → t * N = -k := by
    intro t h0 h1
    rw [h0, h1] at q3 hP
    have e1 : t ^ 2 * N - 2 * t * ((b + p * c) * Q 0 + q * c * Q 1) = m := by rw [hN, hm]; linear_combination -q3
    have e2 : (t * N + k) * (k * t - m) = 0 := by linear_combination k * e1 + t * key
    rcases mul_eq_zero.1 e2 with h | h
    · linarith
    · exfalso
      have h2 : 0 < q ^ 2 * (1 + x + y) * (1 - t * (b + c)) := by
        refine lt_of_lt_of_eq hP ?_; ring
      have h3 : 0 < 1 - t * (b + c) := pos_of_mul_pos_right h2 (by positivity)
      have h4 := mul_pos k0 h3
      have h5 : k * t = m := by linarith
      have : k * (1 - t * (b + c)) = k - m * (b + c) := by rw [← h5]; ring
      linarith
  have hOP : (!₂[b + p * c, q * c] : Pt) ≠ P := by
    intro h
    have := tl 1 (by rw [← h]; simp) (by rw [← h]; simp)
    linarith
  refine ⟨hOP, ?_, ?_⟩
  · intro hF
    simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at hF
    obtain ⟨t, ht⟩ : ∃ t, t = (P 0 * (b + p * c) + P 1 * (q * c)) / N := ⟨_, rfl⟩
    have h0 : P 0 = t * (b + p * c) := by rw [ht]; field_simp; rw [hN]; linear_combination (-(c*q))*hF
    have h1 : P 1 = t * (q * c) := by rw [ht]; field_simp; rw [hN]; linear_combination (c*p + b)*hF
    have tN := tl t h0 h1
    have t0 : t < 0 := by
      by_contra h; push Not at h
      have := mul_nonneg h N0.le; linarith
    have cQ : (0 : ℝ) < q ^ 2 := by positivity
    have n1 : cr P !₂[1, 0] P !₂[-k, 0] ≠ 0 := by
      simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (1 - P 0) * (0 - P 1) - (0 - P 1) * (-k - P 0) = -((1 + k) * P 1) by ring, h1]
      exact neg_ne_zero.2 (mul_ne_zero (by positivity) (mul_ne_zero t0.ne (mul_ne_zero q0 c0.ne')))
    have n2 : cr P !₂[p, q] P !₂[-(j * p), -(j * q)] ≠ 0 := by
      simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h0, h1, show (p - t * (b + p * c)) * (-(j * q) - t * (q * c)) - (q - t * (q * c)) * (-(j * p) - t * (b + p * c))
        = (1 + j) * (t * (q * b)) by ring]
      exact mul_ne_zero (by positivity) (mul_ne_zero t0.ne (mul_ne_zero q0 b0.ne'))
    obtain ⟨Z1, z1, z2⟩ := circ_exists n1
    obtain ⟨Z2, z3, z4⟩ := circ_exists n2
    obtain ⟨I1, X1, Y1, W1, i1⟩ := inc_exists n1
    obtain ⟨I2, X2, Y2, W2, i2⟩ := inc_exists n2
    have z5 : dist Z1 P = dist Z1 !₂[b + p * c, q * c] := by
      rw [dist_eq_iff] at *
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1] at *
      have y1 : 2 * Z1 0 = 1 - k := by apply mul_left_cancel₀ (by positivity : 1 + k ≠ 0); linear_combination z1 - z2
      apply mul_left_cancel₀ t0.ne; linear_combination (t - 1)*z1 + (-t + 1)*y1 + (t - 1)*tN + (-t^2 + t)*hN
    have z6 : dist Z2 P = dist Z2 !₂[b + p * c, q * c] := by
      rw [dist_eq_iff] at *
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1] at *
      have y2 : 2 * (Z2 0 * p + Z2 1 * q) = n - k := by
        apply mul_left_cancel₀ (by positivity : 1 + j ≠ 0); linear_combination z3 - z4 + (j + 1)*kj + (j^2 - 1)*hn
      apply mul_left_cancel₀ t0.ne; linear_combination (t - 1)*z3 + (-t + 1)*y2 + (t - 1)*tN + (-t^2 + t)*hN + (-t + 1)*hn
    have d1 : dist (!₂[b + p * c, q * c] : Pt) !₂[1, 0] = dist !₂[b + p * c, q * c] !₂[-k, 0] := by rw [dist_eq_iff]; simpa using o2
    have d2 : dist (!₂[b + p * c, q * c] : Pt) !₂[1, 0] = dist !₂[b + p * c, q * c] !₂[p, q] := by rw [dist_eq_iff]; simpa using o1
    have d3 : dist (!₂[b + p * c, q * c] : Pt) !₂[1, 0] = dist !₂[b + p * c, q * c] !₂[-(j * p), -(j * q)] := by rw [dist_eq_iff]; simpa using o3
    obtain ⟨g1, s, s0, s1, s2⟩ := arc_unique i1 d1 z1 z2 z5 (by
      simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [h1]
      have : 0 < -t * ((1 + k) ^ 2 * (q ^ 2 * c ^ 2)) := mul_pos (by linarith) (by positivity)
      linarith)
    obtain ⟨g2, s', s0', s1', s2'⟩ := arc_unique i2 (d2.symm.trans d3) z3 z4 z6 (by
      simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [h0, h1]
      have : 0 < -t * ((1 + j) ^ 2 * (q ^ 2 * b ^ 2)) := mul_pos (by linarith) (by positivity)
      linarith)
    have e := vec_eq (dist_ne_zero.2 hOP) s0 s0' s1 s2 s1' s2' (g1.trans (d2.trans g2.symm))
    subst e
    exact ⟨I1, ⟨_, _, _, i1⟩, _, _, _, i2⟩
  · rintro ⟨I, ⟨X1, Y1, W1, i1⟩, X2, Y2, W2, i2⟩
    obtain ⟨M, s, s0, a1, a2, a3, a4, a5⟩ := arc i1
    obtain ⟨M', s', s0', b1, b2, b3, b4, b5⟩ := arc i2
    rw [dist_eq_iff] at a3 a4 b3 b4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a3 a4 b3 b4
    have u1 : 2 * M 0 = 1 - k := by apply mul_left_cancel₀ (by positivity : 1 + k ≠ 0); linear_combination -a3
    have u2 : 2 * (M' 0 * p + M' 1 * q) = n - k := by
      apply mul_left_cancel₀ (by positivity : 1 + j ≠ 0); linear_combination (-1)*b3 + (j + 1)*kj + (j^2 - 1)*hn
    have u3 : 2 * (M 0 * I 0 + M 1 * I 1) = I 0 ^ 2 + I 1 ^ 2 - k := by linear_combination a4 + u1
    have u4 : 2 * (M' 0 * I 0 + M' 1 * I 1) = I 0 ^ 2 + I 1 ^ 2 - k := by linear_combination b4 + u2 + hn
    have ss : s = s' := by
      have h : (s - s') * ((I 0 - P 0) * I 0 + (I 1 - P 1) * I 1) = 0 := by
        rw [a1, a2] at u3; rw [b1, b2] at u4; linear_combination (u3 - u4) / 2
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · exfalso
        rw [a1, a2] at u3
        have : I 0 ^ 2 + I 1 ^ 2 = -k := by linear_combination u3 - 2 * s * h
        have h1 := sq_nonneg (I 0)
        have h2 := sq_nonneg (I 1)
        linarith
    subst ss
    have M0 : M' 0 = M 0 := by rw [a1, b1]
    have M1 : M' 1 = M 1 := by rw [a2, b2]
    rw [M0, M1] at u2
    have m0 : M 0 = b + p * c := by linarith
    have m1' : M 1 = q * c := by
      apply mul_left_cancel₀ q0; rw [m0] at u2; linear_combination (u2 - w2) / 2 + c * hn
    have eM : M = !₂[b + p * c, q * c] := pt_ext (by simpa using m0) (by simpa using m1')
    have eM' : M' = M := pt_ext M0 M1
    obtain ⟨Z1, z1, z2⟩ := circ_exists (cr_ne_of_inside i1.1)
    obtain ⟨Z2, z3, z4⟩ := circ_exists (cr_ne_of_inside i2.1)
    have z5 := a5 Z1 z1 z2
    have z6 := b5 Z2 z3 z4
    rw [eM', eM] at z6; rw [eM] at z5
    simp only [OnLine]
    by_contra hF
    rw [dist_eq_iff] at z1 z2 z3 z4 z5 z6
    simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    -- both circles have the same center, so it is `O`
    have y1 : 2 * Z1 0 = 1 - k := by apply mul_left_cancel₀ (by positivity : 1 + k ≠ 0); linear_combination z1 - z2
    have y2 : 2 * (Z2 0 * p + Z2 1 * q) = n - k := by
      apply mul_left_cancel₀ (by positivity : 1 + j ≠ 0); linear_combination z3 - z4 + (j + 1)*kj + (j^2 - 1)*hn
    have y3 : (Z1 0 - Z2 0) * P 0 + (Z1 1 - Z2 1) * P 1 = 0 := by linear_combination (-1/2)*z1 + (1/2)*z3 + (1/2)*y1 + (-1/2)*y2 + (-1/2)*hn
    have y4 : (Z1 0 - Z2 0) * (b + p * c) + (Z1 1 - Z2 1) * (q * c) = 0 := by linear_combination (-1/2)*(z1 - z5) + (1/2)*(z3 - z6) + (1/2)*y1 + (-1/2)*y2 + (-1/2)*hn
    have y5 : Z1 0 - Z2 0 = 0 := by
      apply mul_left_cancel₀ hF; linear_combination P 1 * y4 - (q * c) * y3
    have y6 : Z1 1 - Z2 1 = 0 := by
      apply mul_left_cancel₀ hF; linear_combination (b + p * c) * y3 - P 0 * y4
    have e0 : Z1 0 = b + p * c := by linarith
    have e1 : Z1 1 = q * c := by
      apply mul_left_cancel₀ q0
      have : Z2 1 = Z1 1 := by linarith
      rw [this, show Z2 0 = b + p * c by linarith] at y2; linear_combination (y2 - w2) / 2 + c * hn
    rw [e0, e1] at z1 z5
    have : (b + p * c - 1) ^ 2 + (q * c - 0) ^ 2 = 0 := by rw [← z1, z5]; ring
    have h1 := sq_nonneg (b + p * c - 1)
    have h2 := sq_nonneg (q * c - 0)
    have h3 : b + p * c - 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    linarith

/-- The diagonals `BD` and `CE` of the quadrilateral meet. -/
lemma cross_ex {A B C D E : Pt} (tri : cr A B A C ≠ 0) (hE : E ∈ segment ℝ A B) (hE1 : E ≠ A) (hD : D ∈ segment ℝ A C) (hD1 : D ≠ A)
    (hE2 : E ≠ B) (hD2 : D ≠ C) :
    ∃ F, F ≠ B ∧ OnLine F B D ∧ OnLine F C E ∧ ∀ X, OnLine X B D → OnLine X C E → X = F := by
  obtain ⟨e, e0, e1, hE⟩ := seg_param hE
  obtain ⟨d, d0, d1, hD⟩ := seg_param hD
  have e0 : 0 < e := lt_of_le_of_ne e0 (by rintro rfl; apply hE1; rw [hE]; apply pt_ext <;> simp)
  have d0 : 0 < d := lt_of_le_of_ne d0 (by rintro rfl; apply hD1; rw [hD]; apply pt_ext <;> simp)
  have e1 : e < 1 := lt_of_le_of_ne e1 (by rintro rfl; apply hE2; rw [hE]; apply pt_ext <;> simp)
  have d1 : d < 1 := lt_of_le_of_ne d1 (by rintro rfl; apply hD2; rw [hD]; apply pt_ext <;> simp)
  have ed : 0 < 1 - e * d := by nlinarith
  obtain ⟨F, hF⟩ : ∃ F : Pt, F = !₂[((1 - e) * (1 - d) * A 0 + e * (1 - d) * B 0 + d * (1 - e) * C 0) / (1 - e * d),
    ((1 - e) * (1 - d) * A 1 + e * (1 - d) * B 1 + d * (1 - e) * C 1) / (1 - e * d)] := ⟨_, rfl⟩
  have f0 : (1 - e * d) * F 0 = (1 - e) * (1 - d) * A 0 + e * (1 - d) * B 0 + d * (1 - e) * C 0 := by rw [hF]; simp; field_simp
  have f1 : (1 - e * d) * F 1 = (1 - e) * (1 - d) * A 1 + e * (1 - d) * B 1 + d * (1 - e) * C 1 := by rw [hF]; simp; field_simp
  clear hF
  subst hE hD
  have nd : (1 - e * d) * cr A B A C ≠ 0 := mul_ne_zero ed.ne' tri
  have g1 : OnLine F B !₂[A 0 + d * (C 0 - A 0), A 1 + d * (C 1 - A 1)] := by
    apply mul_left_cancel₀ ed.ne'
    simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (A 0 + d * (C 0 - A 0) - B 0) * f1 - (A 1 + d * (C 1 - A 1) - B 1) * f0
  have g2 : OnLine F C !₂[A 0 + e * (B 0 - A 0), A 1 + e * (B 1 - A 1)] := by
    apply mul_left_cancel₀ ed.ne'
    simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (A 0 + e * (B 0 - A 0) - C 0) * f1 - (A 1 + e * (B 1 - A 1) - C 1) * f0
  refine ⟨F, ?_, g1, g2, ?_⟩
  · rintro rfl
    apply tri
    have : (1 - e) * cr A F A C = 0 := by
      simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at g2 ⊢; linear_combination g2
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  · intro X x1 x2
    simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at g1 g2 x1 x2 nd
    have y1 := sub_eq_zero.2 (x1.trans g1.symm)
    have y2 := sub_eq_zero.2 (x2.trans g2.symm)
    apply pt_ext
    · apply mul_left_cancel₀ nd
      linear_combination (A 0 + e * (B 0 - A 0) - C 0) * y1 - (A 0 + d * (C 0 - A 0) - B 0) * y2
    · apply mul_left_cancel₀ nd
      linear_combination (A 1 + e * (B 1 - A 1) - C 1) * y1 - (A 1 + d * (C 1 - A 1) - B 1) * y2

/-- USA TST 2011 Problem 7.
`ABC` is an acute triangle with circumcircle `Ω` (center `Q`, radius `R`). The circle `ω` with center `O` and radius `ρ` passes
through `B` and `C` and meets the sides `AB`, `AC` at the inner points `E`, `D`. The point `P` is on the arc `BAC` of `Ω`: on `Ω`
and strictly on the same side of `BC` as `A`. Then `O ≠ P`, and the lines `BD`, `CE`, `OP` have a common point if and only if the
triangles `PBD` and `PCE` have the same incenter `I`. (If `P`, `B`, `D` or `P`, `C`, `E` are on a line there is no incenter and
both sides are false.) Only the angles at `B` and `C` have to be acute; that `ABC` is scalene is not needed. -/
theorem tst2011_p7 (A B C D E O P Q : Pt) (R ρ : ℝ) (tri : ¬Collinear ℝ ({A, B, C} : Set Pt))
    (hB : ∠ A B C < Real.pi / 2) (hC : ∠ A C B < Real.pi / 2)
    (hQA : dist A Q = R) (hQB : dist B Q = R) (hQC : dist C Q = R) (hQP : dist P Q = R)
    (hOB : dist B O = ρ) (hOC : dist C O = ρ) (hOD : dist D O = ρ) (hOE : dist E O = ρ)
    (hE : E ∈ segment ℝ A B) (hEA : E ≠ A) (hEB : E ≠ B) (hD : D ∈ segment ℝ A C) (hDA : D ≠ A) (hDC : D ≠ C)
    (hP : 0 < cr B C B P * cr B C B A) :
    O ≠ P ∧ ((∃ X, OnLine X B D ∧ OnLine X C E ∧ OnLine X O P) ↔
      ∃ I, (∃ X Y Z, Incircle I X Y Z P B D) ∧ ∃ X Y Z, Incircle I X Y Z P C E) := by
  rw [col_iff] at tri
  rw [ang_acute] at hB hC
  obtain ⟨F, f0, f1, f2, f3⟩ := cross_ex tri hE hEA hD hDA hEB hDC
  obtain ⟨T, k, hT, eF, eB⟩ := frame F B f0
  have sgn : 0 < cr (T B) (T C) (T B) (T P) * cr (T B) (T C) (T B) (T A) := by
    rw [hT.cr, hT.cr]; have := mul_pos (mul_pos hT.pos hT.pos) hP; linarith
  rw [dist_comm] at hQA hQB hQC hQP hOB hOC hOD hOE
  have h := core (T A) (T B) (T C) (T O) (T Q) (T D) (T E) (T P) (T F) eF eB ((hT.cr_ne ..).2 tri) ((hT.dot_pos ..).2 hB)
    ((hT.dot_pos ..).2 hC) ((hT.dist ..).2 (hQB.trans hQC.symm)) ((hT.dist ..).2 (hQB.trans hQA.symm)) ((hT.dist ..).2 (hQB.trans hQP.symm))
    ((hT.dist ..).2 (hOB.trans hOC.symm)) ((hT.dist ..).2 (hOB.trans hOD.symm)) ((hT.dist ..).2 (hOB.trans hOE.symm))
    ((hT.seg ..).2 hE) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) ((hT.seg ..).2 hD) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj])
    ((hT.onLine ..).2 f1) ((hT.onLine ..).2 f2) sgn
  rw [Ne, hT.inj, hT.onLine] at h
  refine ⟨h.1, ?_⟩
  have e1 : (∃ X, OnLine X B D ∧ OnLine X C E ∧ OnLine X O P) ↔ OnLine F O P := by
    constructor
    · rintro ⟨X, x1, x2, x3⟩; rwa [f3 X x1 x2] at x3
    · intro x; exact ⟨F, f1, f2, x⟩
  rw [e1, h.2]
  constructor
  · rintro ⟨I, ⟨X, Y, Z, i1⟩, X', Y', Z', i2⟩
    obtain ⟨I, rfl⟩ := hT.sur I
    obtain ⟨X, rfl⟩ := hT.sur X; obtain ⟨Y, rfl⟩ := hT.sur Y; obtain ⟨Z, rfl⟩ := hT.sur Z
    obtain ⟨X', rfl⟩ := hT.sur X'; obtain ⟨Y', rfl⟩ := hT.sur Y'; obtain ⟨Z', rfl⟩ := hT.sur Z'
    exact ⟨I, ⟨_, _, _, (hT.incircle ..).1 i1⟩, _, _, _, (hT.incircle ..).1 i2⟩
  · rintro ⟨I, ⟨X, Y, Z, i1⟩, X', Y', Z', i2⟩
    exact ⟨T I, ⟨_, _, _, (hT.incircle ..).2 i1⟩, _, _, _, (hT.incircle ..).2 i2⟩

#print axioms tst2011_p7
