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

/-- `X` is the second intersection of the line `PS` with the circle around `W` through `P` (`X = P` if the line is tangent). -/
def Second (X P S W : Pt) : Prop :=
  dist W X = dist W P ∧ OnLine X P S ∧ (X = P → Perp W P P S)

/-- `H` is the orthocenter of `ABC`. -/
def IsOrtho (H A B C : Pt) : Prop := Perp A H B C ∧ Perp B H C A ∧ Perp C H A B

lemma second_eq {X P S W : Pt} (hne : S ≠ P) (h : Second X P S W) :
    (X 0 - P 0) * dot P S P S = -2 * dot W P P S * (S 0 - P 0) ∧ (X 1 - P 1) * dot P S P S = -2 * dot W P P S * (S 1 - P 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [dist_eq_iff] at h1
  have n : 0 < dot P S P S := by
    have : S 0 - P 0 ≠ 0 ∨ S 1 - P 1 ≠ 0 := by
      by_contra h; push Not at h; exact hne (pt_ext (by linarith) (by linarith))
    rw [show dot P S P S = (S 0 - P 0) ^ 2 + (S 1 - P 1) ^ 2 by simp only [dot]; ring]; rcases this with h | h <;> positivity
  obtain ⟨t, ht⟩ : ∃ t, t = dot P S P X / dot P S P S := ⟨_, rfl⟩
  have ht' : t * dot P S P S = dot P S P X := by rw [ht]; field_simp
  have e0 : X 0 - P 0 = t * (S 0 - P 0) := by
    apply mul_right_cancel₀ n.ne'; simp only [dot, OnLine, cr] at *; linear_combination -(S 0 - P 0) * ht' - (S 1 - P 1) * h2
  have e1 : X 1 - P 1 = t * (S 1 - P 1) := by
    apply mul_right_cancel₀ n.ne'; simp only [dot, OnLine, cr] at *; linear_combination -(S 1 - P 1) * ht' + (S 0 - P 0) * h2
  have key : t * dot P S P S = -2 * dot W P P S := by
    by_cases t0 : t = 0
    · have : X = P := pt_ext (by rw [t0] at e0; linarith) (by rw [t0] at e1; linarith)
      rw [t0, h3 this]; ring
    · apply mul_left_cancel₀ t0
      have a0 : X 0 = P 0 + t * (S 0 - P 0) := by linarith
      have a1 : X 1 = P 1 + t * (S 1 - P 1) := by linarith
      rw [a0, a1] at h1; simp only [dot]; linear_combination h1
  constructor
  · rw [e0]; linear_combination (S 0 - P 0) * key
  · rw [e1]; linear_combination (S 1 - P 1) * key

set_option maxRecDepth 5000 in
lemma side_num {a b c d e f t u v n k : ℝ} (h1 : a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2) = 0) (h2 : a ^ 2 + b ^ 2 - (e ^ 2 + f ^ 2) = 0)
    (hu : u = t * (a + c + e) - (c + e) / 2) (hv : v = t * (b + d + f) - (d + f) / 2)
    (hn : n = u ^ 2 + v ^ 2) (hk : k = u * a + v * b) :
    ((c - a) * (n * ((d + f) / 2 - b) + k * v) - (d - b) * (n * ((c + e) / 2 - a) + k * u)) * ((e - a) ^ 2 + (f - b) ^ 2) =
    (u * ((b - f) / 2) - v * ((a - e) / 2)) * ((c - a) * (e - a) + (d - b) * (f - b)) *
      (2 * (t * (a ^ 2 + b ^ 2 + 2 * (a * e + b * f)) - (a * e + b * f))) := by
  subst hn hk hu hv
  linear_combination (4*a^2*b*c*t^2 + 4*b^3*c*t^2 - 4*a^3*d*t^2 - 4*a*b^2*d*t^2 - 16*a^2*c*d*t^2 - 16*b^2*c*d*t^2 - 4*a^2*b*e*t^2 - 4*b^3*e*t^2 - 8*a*b*c*e*t^2 + 4*a^2*d*e*t^2 - 4*b^2*d*e*t^2 - 16*a*b*e^2*t^2 + 4*b*c*e^2*t^2 - 12*a*d*e^2*t^2 + 16*c*d*e^2*t^2 + 20*b*e^3*t^2 + 12*d*e^3*t^2 + 4*a^3*f*t^2 + 4*a*b^2*f*t^2 - 12*a^2*c*f*t^2 - 20*b^2*c*f*t^2 + 8*a*b*d*f*t^2 + 24*a^2*e*f*t^2 - 8*b^2*e*f*t^2 + 8*a*c*e*f*t^2 - 8*b*d*e*f*t^2 - 20*a*e^2*f*t^2 + 4*c*e^2*f*t^2 - 8*e^3*f*t^2 + 16*a*b*f^2*t^2 + 12*b*c*f^2*t^2 - 4*a*d*f^2*t^2 + 16*c*d*f^2*t^2 + 20*b*e*f^2*t^2 + 12*d*e*f^2*t^2 - 20*a*f^3*t^2 + 4*c*f^3*t^2 - 8*e*f^3*t^2 + 12*a^2*c*d*t + 12*b^2*c*d*t + 8*a*b*c*e*t - 4*a^2*d*e*t + 4*b^2*d*e*t + 12*a*b*e^2*t - 8*b*c*e^2*t + 16*a*d*e^2*t - 12*c*d*e^2*t - 12*b*e^3*t - 12*d*e^3*t + 8*a^2*c*f*t + 16*b^2*c*f*t - 8*a*b*d*f*t - 16*a^2*e*f*t + 8*b^2*e*f*t - 8*a*c*e*f*t + 8*b*d*e*f*t + 12*a*e^2*f*t + 4*e^3*f*t - 12*a*b*f^2*t - 16*b*c*f^2*t + 8*a*d*f^2*t - 12*c*d*f^2*t - 12*b*e*f^2*t - 12*d*e*f^2*t + 12*a*f^3*t + 4*e*f^3*t - 2*a^2*c*d - 2*b^2*c*d - 2*a*b*c*e + 2*a^2*d*e - 2*a*b*e^2 + 2*b*c*e^2 - 4*a*d*e^2 + 2*c*d*e^2 + 2*b*e^3 + 2*d*e^3 - 2*a^2*c*f - 4*b^2*c*f + 2*a*b*d*f + 2*a^2*e*f - 2*b^2*e*f + 2*a*c*e*f - 2*b*d*e*f - 2*a*e^2*f + 2*a*b*f^2 + 4*b*c*f^2 - 2*a*d*f^2 + 2*c*d*f^2 + 2*b*e*f^2 + 2*d*e*f^2 - 2*a*f^3) / 8 * h1 + (16*a*b*c^2*t^2 + 32*b^2*c*d*t^2 - 16*c^3*d*t^2 - 16*a*b*d^2*t^2 - 16*c*d^3*t^2 + 16*a*b*c*e*t^2 - 16*b*c^2*e*t^2 + 16*b^2*d*e*t^2 + 8*a*c*d*e*t^2 - 8*c^2*d*e*t^2 - 8*b*d^2*e*t^2 - 8*d^3*e*t^2 - 8*a*b*e^2*t^2 - 4*b*c*e^2*t^2 + 4*a*d*e^2*t^2 + 8*c*d*e^2*t^2 - 4*b*e^3*t^2 + 4*d*e^3*t^2 + 16*b^2*c*f*t^2 + 8*a*c^2*f*t^2 - 8*c^3*f*t^2 - 16*a*b*d*f*t^2 - 8*b*c*d*f*t^2 + 16*a*d^2*f*t^2 - 8*c*d^2*f*t^2 - 16*b^2*e*f*t^2 + 16*d^2*e*f*t^2 + 4*a*e^2*f*t^2 - 4*c*e^2*f*t^2 + 8*a*b*f^2*t^2 - 4*b*c*f^2*t^2 + 4*a*d*f^2*t^2 - 8*c*d*f^2*t^2 - 4*b*e*f^2*t^2 + 4*d*e*f^2*t^2 + 4*a*f^3*t^2 - 4*c*f^3*t^2 - 12*a*b*c^2*t + 4*b*c^3*t - 24*b^2*c*d*t - 4*a*c^2*d*t + 12*c^3*d*t + 12*a*b*d^2*t + 4*b*c*d^2*t - 4*a*d^3*t + 12*c*d^3*t - 12*a*b*c*e*t + 8*b*c^2*e*t - 12*b^2*d*e*t - 4*a*c*d*e*t + 8*c^2*d*e*t + 4*b*d^2*e*t + 8*d^3*e*t + 4*a*b*e^2*t + 4*b*c*e^2*t - 8*c*d*e^2*t + 4*b*e^3*t - 4*d*e^3*t - 12*b^2*c*f*t - 4*a*c^2*f*t + 4*c^3*f*t + 12*a*b*d*f*t + 4*b*c*d*f*t - 8*a*d^2*f*t + 4*c*d^2*f*t + 8*b^2*e*f*t - 4*a*c*e*f*t + 4*c^2*e*f*t + 4*b*d*e*f*t - 12*d^2*e*f*t - 4*a*e^2*f*t + 4*c*e^2*f*t - 4*a*b*f^2*t - 4*a*d*f^2*t + 8*c*d*f^2*t + 4*b*e*f^2*t - 4*d*e*f^2*t - 4*a*f^3*t + 4*c*f^3*t + 2*a*b*c^2 - b*c^3 + 4*b^2*c*d + a*c^2*d - 2*c^3*d - 2*a*b*d^2 - b*c*d^2 + a*d^3 - 2*c*d^3 + 2*a*b*c*e - b*c^2*e + 2*b^2*d*e - c^2*d*e - b*d^2*e - d^3*e - b*c*e^2 - a*d*e^2 + 2*c*d*e^2 - b*e^3 + d*e^3 + 2*b^2*c*f + a*c^2*f - c^3*f - 2*a*b*d*f + a*d^2*f - c*d^2*f + 2*a*c*e*f - 2*c^2*e*f - 2*b*d*e*f + 2*d^2*e*f + a*e^2*f - c*e^2*f + b*c*f^2 + a*d*f^2 - 2*c*d*f^2 - b*e*f^2 + d*e*f^2 + a*f^3 - c*f^3) / 8 * h2

/-- `A`, `B`, `C` at the same distance from `0`, `S = t (A + B + C)`, `X` from the line `PS`, `P` the midpoint of `BC`. -/
lemma side {A B C S P Q W X : Pt} {t : ℝ} (h1 : A 0 ^ 2 + A 1 ^ 2 = B 0 ^ 2 + B 1 ^ 2) (h2 : A 0 ^ 2 + A 1 ^ 2 = C 0 ^ 2 + C 1 ^ 2)
    (s0 : S 0 = t * (A 0 + B 0 + C 0)) (s1 : S 1 = t * (A 1 + B 1 + C 1))
    (p0 : P 0 = (B 0 + C 0) / 2) (p1 : P 1 = (B 1 + C 1) / 2) (q0 : Q 0 = (A 0 + B 0) / 2) (q1 : Q 1 = (A 1 + B 1) / 2)
    (w0 : W 0 = (A 0 + B 0 + C 0) / 2) (w1 : W 1 = (A 1 + B 1 + C 1) / 2) (hne : S ≠ P) (hX : Second X P S W) :
    cr A B A X * dot P S P S * dot A C A C = cr P S P Q * dot A B A C *
      (2 * (t * (A 0 ^ 2 + A 1 ^ 2 + 2 * (A 0 * C 0 + A 1 * C 1)) - (A 0 * C 0 + A 1 * C 1))) := by
  obtain ⟨e0, e1⟩ := second_eq hne hX
  have hu : S 0 - P 0 = t * (A 0 + B 0 + C 0) - (B 0 + C 0) / 2 := by rw [s0, p0]
  have hv : S 1 - P 1 = t * (A 1 + B 1 + C 1) - (B 1 + C 1) / 2 := by rw [s1, p1]
  have a0 : dot P S P S = (S 0 - P 0) ^ 2 + (S 1 - P 1) ^ 2 := by simp only [dot]; ring
  have a1 : -2 * dot W P P S = (S 0 - P 0) * A 0 + (S 1 - P 1) * A 1 := by
    simp only [dot]; rw [w0, w1, p0, p1]; ring
  have := side_num (sub_eq_zero.2 h1) (sub_eq_zero.2 h2) hu hv a0 a1
  have l1 : cr A B A X * dot P S P S = (B 0 - A 0) * (dot P S P S * ((B 1 + C 1) / 2 - A 1) + -2 * dot W P P S * (S 1 - P 1)) -
      (B 1 - A 1) * (dot P S P S * ((B 0 + C 0) / 2 - A 0) + -2 * dot W P P S * (S 0 - P 0)) := by
    rw [← p0, ← p1]; rw [cr]; linear_combination (B 0 - A 0) * e1 - (B 1 - A 1) * e0
  have l2 : cr P S P Q = (S 0 - P 0) * ((A 1 - C 1) / 2) - (S 1 - P 1) * ((A 0 - C 0) / 2) := by
    rw [cr, q0, q1, p0, p1]; ring
  rw [l1, l2]; rw [show dot A C A C = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 by rw [dot]; ring,
    show dot A B A C = (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) by rw [dot]]
  exact this

lemma meet1 {A B C X Y Z : Pt} (tri : cr A B A C ≠ 0) (h : cr A X B Y ≠ 0)
    (hP : cr A B A X * cr B C B Y * cr C A C Z + cr A C A X * cr B A B Y * cr C B C Z = 0) :
    ∃ K, OnLine K A X ∧ OnLine K B Y ∧ OnLine K C Z := by
  obtain ⟨s, hs⟩ : ∃ s, s = cr A B B Y / cr A X B Y := ⟨_, rfl⟩
  have hs' : s * cr A X B Y = cr A B B Y := by rw [hs]; field_simp
  refine ⟨!₂[A 0 + s * (X 0 - A 0), A 1 + s * (X 1 - A 1)], ?_, ?_, ?_⟩
  · simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at *; linear_combination -hs'
  · have n := mul_ne_zero tri h
    apply mul_left_cancel₀ n
    simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linear_combination -hP + ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) * ((Z 0 - C 0) * (X 1 - A 1) - (Z 1 - C 1) * (X 0 - A 0)) * hs'

/-- Ceva with cross products, parallel lines included. -/
lemma conc {A B C X Y Z : Pt} (tri : cr A B A C ≠ 0)
    (hP : cr A B A X * cr B C B Y * cr C A C Z + cr A C A X * cr B A B Y * cr C B C Z = 0) :
    (∃ K, OnLine K A X ∧ OnLine K B Y ∧ OnLine K C Z) ∨ (Para A X B Y ∧ Para B Y C Z ∧ Para C Z A X) := by
  by_cases h1 : cr A X B Y = 0
  · by_cases h2 : cr B Y C Z = 0
    · by_cases h3 : cr C Z A X = 0
      · exact Or.inr ⟨h1, h2, h3⟩
      · obtain ⟨K, a, b, c⟩ := meet1 (by rwa [(cr_perm A B C).2.1]) h3 (by linear_combination hP)
        exact Or.inl ⟨K, b, c, a⟩
    · obtain ⟨K, a, b, c⟩ := meet1 (by rwa [(cr_perm A B C).1]) h2 (by linear_combination hP)
      exact Or.inl ⟨K, c, a, b⟩
  · exact Or.inl (meet1 tri h1 hP)

lemma fin {u1 u2 u3 v1 v2 v3 d1 d2 d3 d4 d5 d6 m1 m2 m3 a b c p q r : ℝ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0)
    (h4 : d4 ≠ 0) (h5 : d5 ≠ 0) (h6 : d6 ≠ 0) (x1 : u1 * d1 * d4 = -m1 * a * p) (y1 : u2 * d2 * d5 = -m2 * b * q)
    (z1 : u3 * d3 * d6 = -m3 * c * r) (x2 : v1 * d1 * d5 = m2 * a * q) (y2 : v2 * d2 * d6 = m3 * b * r)
    (z2 : v3 * d3 * d4 = m1 * c * p) : u1 * u2 * u3 + v1 * v2 * v3 = 0 := by
  have N : d1 * d2 * d3 * (d4 * d5 * d6) ≠ 0 := by positivity
  apply mul_left_cancel₀ N
  have U : d1 * d2 * d3 * (d4 * d5 * d6) * (u1 * u2 * u3) = (-m1 * a * p) * (-m2 * b * q) * (-m3 * c * r) := by
    rw [← x1, ← y1, ← z1]; ring
  have V : d1 * d2 * d3 * (d4 * d5 * d6) * (v1 * v2 * v3) = (m2 * a * q) * (m3 * b * r) * (m1 * c * p) := by
    rw [← x2, ← y2, ← z2]; ring
  linear_combination U + V

/-- The claim with the circumcenter at the origin. -/
lemma core {A B C O H W S P Q R X Y Z : Pt} (eO : O = !₂[0, 0]) (tri : cr A B A C ≠ 0)
    (hne : ¬ (dist A B = dist B C ∧ dist B C = dist C A)) (hO : dist O A = dist O B ∧ dist O A = dist O C)
    (hH : IsOrtho H A B C) (hP : P 0 = (B 0 + C 0) / 2 ∧ P 1 = (B 1 + C 1) / 2)
    (hQ : Q 0 = (C 0 + A 0) / 2 ∧ Q 1 = (C 1 + A 1) / 2) (hR : R 0 = (A 0 + B 0) / 2 ∧ R 1 = (A 1 + B 1) / 2)
    (hW : dist W P = dist W Q ∧ dist W P = dist W R)
    (hS : OnLine S O H) (sP : S ≠ P) (sQ : S ≠ Q) (sR : S ≠ R)
    (hX : Second X P S W) (hY : Second Y Q S W) (hZ : Second Z R S W) :
    O ≠ H ∧ ((∃ K, OnLine K A X ∧ OnLine K B Y ∧ OnLine K C Z) ∨ (Para A X B Y ∧ Para B Y C Z ∧ Para C Z A X)) := by
  subst eO
  obtain ⟨p0, p1⟩ := hP
  obtain ⟨q0, q1⟩ := hQ
  obtain ⟨r0, r1⟩ := hR
  simp only [dist_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at hO hW
  have h1 : A 0 ^ 2 + A 1 ^ 2 = B 0 ^ 2 + B 1 ^ 2 := by linear_combination hO.1
  have h2 : A 0 ^ 2 + A 1 ^ 2 = C 0 ^ 2 + C 1 ^ 2 := by linear_combination hO.2
  have tri' := tri
  have hH0 : H 0 = A 0 + B 0 + C 0 ∧ H 1 = A 1 + B 1 + C 1 := by
    obtain ⟨k1, k2, -⟩ := hH
    simp only [Perp, dot, cr] at k1 k2 tri
    constructor <;> apply mul_left_cancel₀ tri
    · linear_combination (-A 1 + C 1)*h1 + (A 1 - B 1)*h2 + (A 1 - C 1)*k1 + (B 1 - C 1)*k2
    · linear_combination (A 0 - C 0)*h1 + (-A 0 + B 0)*h2 + (-A 0 + C 0)*k1 + (-B 0 + C 0)*k2
  have hW0 : W 0 = (A 0 + B 0 + C 0) / 2 ∧ W 1 = (A 1 + B 1 + C 1) / 2 := by
    rw [p0, p1, q0, q1, r0, r1] at hW
    obtain ⟨k1, k2⟩ := hW
    simp only [cr] at tri
    constructor <;> apply mul_left_cancel₀ tri
    · linear_combination ((-A 1 + C 1)*h1 + (A 1 - B 1)*h2) / 4 + (A 1 - C 1)*k1 + (-A 1 + B 1)*k2
    · linear_combination ((A 0 - C 0)*h1 + (-A 0 + B 0)*h2) / 4 + (-A 0 + C 0)*k1 + (A 0 - B 0)*k2
  have oh : ¬ (H 0 = 0 ∧ H 1 = 0) := by
    rintro ⟨g0, g1⟩
    rw [hH0.1] at g0; rw [hH0.2] at g1
    have c0 : C 0 = -A 0 - B 0 := by linarith
    have c1 : C 1 = -A 1 - B 1 := by linarith
    apply hne; rw [dist_eq_iff, dist_eq_iff, c0, c1]; rw [c0, c1] at h2
    constructor
    · linear_combination 3 * h1 + 3 * h2 - 3 * h1
    · linear_combination -3 * h1
  refine ⟨fun h => oh ⟨by rw [← h]; simp, by rw [← h]; simp⟩, conc tri ?_⟩
  have n : 0 < H 0 ^ 2 + H 1 ^ 2 := by
    rcases not_and_or.1 oh with h | h <;> positivity
  obtain ⟨t, ht⟩ : ∃ t, t = (S 0 * H 0 + S 1 * H 1) / (H 0 ^ 2 + H 1 ^ 2) := ⟨_, rfl⟩
  have ht' : t * (H 0 ^ 2 + H 1 ^ 2) = S 0 * H 0 + S 1 * H 1 := by rw [ht]; field_simp
  simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one] at hS
  have s0 : S 0 = t * (A 0 + B 0 + C 0) := by
    rw [← hH0.1]; apply mul_right_cancel₀ n.ne'; linear_combination -H 0 * ht' - H 1 * hS
  have s1 : S 1 = t * (A 1 + B 1 + C 1) := by
    rw [← hH0.2]; apply mul_right_cancel₀ n.ne'; linear_combination -H 1 * ht' + H 0 * hS
  obtain ⟨w0, w1⟩ := hW0
  have x1 := side (A := A) (B := B) (C := C) (Q := R) (t := t) h1 h2 (by rw [s0]; try ring) (by rw [s1]; try ring) (by rw [p0]; try ring) (by rw [p1]; try ring)
    (by rw [r0]; try ring) (by rw [r1]; try ring) (by rw [w0]; try ring) (by rw [w1]; try ring) sP hX
  have x2 := side (A := A) (B := C) (C := B) (Q := Q) (t := t) h2 h1 (by rw [s0]; try ring) (by rw [s1]; try ring) (by rw [p0]; try ring) (by rw [p1]; try ring)
    (by rw [q0]; try ring) (by rw [q1]; try ring) (by rw [w0]; try ring) (by rw [w1]; try ring) sP hX
  have y1 := side (A := B) (B := C) (C := A) (Q := P) (t := t) (h1.symm.trans h2) h1.symm (by rw [s0]; try ring) (by rw [s1]; try ring) (by rw [q0]; try ring) (by rw [q1]; try ring)
    (by rw [p0]; try ring) (by rw [p1]; try ring) (by rw [w0]; try ring) (by rw [w1]; try ring) sQ hY
  have y2 := side (A := B) (B := A) (C := C) (Q := R) (t := t) h1.symm (h1.symm.trans h2) (by rw [s0]; try ring) (by rw [s1]; try ring) (by rw [q0]; try ring) (by rw [q1]; try ring)
    (by rw [r0]; try ring) (by rw [r1]; try ring) (by rw [w0]; try ring) (by rw [w1]; try ring) sQ hY
  have z1 := side (A := C) (B := A) (C := B) (Q := Q) (t := t) h2.symm (h2.symm.trans h1) (by rw [s0]; try ring) (by rw [s1]; try ring) (by rw [r0]; try ring) (by rw [r1]; try ring)
    (by rw [q0]; try ring) (by rw [q1]; try ring) (by rw [w0]; try ring) (by rw [w1]; try ring) sR hZ
  have z2 := side (A := C) (B := B) (C := A) (Q := P) (t := t) (h2.symm.trans h1) h2.symm (by rw [s0]; try ring) (by rw [s1]; try ring) (by rw [r0]; try ring) (by rw [r1]; try ring)
    (by rw [p0]; try ring) (by rw [p1]; try ring) (by rw [w0]; try ring) (by rw [w1]; try ring) sR hZ
  have pos : ∀ U V : Pt, U ≠ V → 0 < dot V U V U := by
    intro U V h; rw [show dot V U V U = dist U V ^ 2 by rw [dist_sq, dot]; ring]; have := dist_pos.2 h; positivity
  have nb : C ≠ A := by rintro rfl; apply tri'; simp only [cr]; ring
  have nc : B ≠ A := by rintro rfl; apply tri'; simp only [cr]; ring
  have na : C ≠ B := by rintro rfl; apply tri'; simp only [cr]; ring
  have sw : ∀ U V, dot U V U V = dot V U V U := by intro U V; simp only [dot]; ring
  have sw2 : ∀ U V, cr U S U V = -cr V S V U := by intro U V; simp only [cr]; ring
  have co : ∀ U V E, dot U V U E = dot U E U V := by intro U V E; simp only [dot]; ring
  rw [sw B A] at y1; rw [sw C A] at z2; rw [sw C B] at z1
  rw [sw2 P R] at x1; rw [sw2 Q P] at y1; rw [sw2 R Q] at z1
  rw [co A C B] at x2; rw [co B A C] at y2; rw [co C B A] at z2
  rw [← h1] at y1 y2; rw [← h2] at z1 z2
  rw [mul_comm (B 0) (A 0), mul_comm (B 1) (A 1)] at y1
  rw [mul_comm (C 0) (B 0), mul_comm (C 1) (B 1)] at z1
  rw [mul_comm (C 0) (A 0), mul_comm (C 1) (A 1)] at z2
  have d1 := pos _ _ sP
  have d2 := pos _ _ sQ
  have d3 := pos _ _ sR
  have d4 := pos _ _ nb
  have d5 := pos _ _ nc
  have d6 := pos _ _ na
  exact fin d1.ne' d2.ne' d3.ne' d4.ne' d5.ne' d6.ne' x1 y1 z1 x2 y2 z2

/-- **TST 2015, problem 6.** Let `ABC` be a triangle that is not equilateral, `O` its circumcenter and `H` its orthocenter,
`Ma`, `Mb`, `Mc` the midpoints of `BC`, `CA`, `AB`, and `N` the center of the nine-point circle (the circle through
`Ma`, `Mb`, `Mc`). Let `S` be a point of the Euler line `OH`, and let `X`, `Y`, `Z` be the second intersections of the lines
`MaS`, `MbS`, `McS` with the nine-point circle (see `Second`; for a tangent line the second intersection is the midpoint
itself). Then `O ≠ H` (so there is an Euler line), and the lines `AX`, `BY`, `CZ` have a common point or are all parallel.

Readings. `S` is not one of the three midpoints, since otherwise one of the lines `MaS`, `MbS`, `McS` is not defined. If
`X = A`, the "line `AX`" is not defined; `OnLine` and `Para` are then true, so the theorem says nothing about that line and
the claim about the other lines still holds as stated. "Concurrent" includes the case of three parallel lines. -/
theorem tst2015_p6 (A B C O H N S Ma Mb Mc X Y Z : Pt) (tri : cr A B A C ≠ 0)
    (hne : ¬ (dist A B = dist B C ∧ dist B C = dist C A)) (hO : dist O A = dist O B ∧ dist O A = dist O C)
    (hH : IsOrtho H A B C) (hMa : Ma = midpoint ℝ B C) (hMb : Mb = midpoint ℝ C A) (hMc : Mc = midpoint ℝ A B)
    (hN : dist N Ma = dist N Mb ∧ dist N Ma = dist N Mc)
    (hS : OnLine S O H) (sa : S ≠ Ma) (sb : S ≠ Mb) (sc : S ≠ Mc)
    (hX : Second X Ma S N) (hY : Second Y Mb S N) (hZ : Second Z Mc S N) :
    O ≠ H ∧ ((∃ K, OnLine K A X ∧ OnLine K B Y ∧ OnLine K C Z) ∨ (Para A X B Y ∧ Para B Y C Z ∧ Para C Z A X)) := by
  have oa : O ≠ A := by
    rintro rfl; apply tri; rw [dist_self] at hO; rw [dist_eq_zero.1 hO.1.symm]; simp [cr]
  obtain ⟨T, k, hT, eO, -⟩ := frame O A oa
  have mid : ∀ U V, T (midpoint ℝ U V) 0 = (T U 0 + T V 0) / 2 ∧ T (midpoint ℝ U V) 1 = (T U 1 + T V 1) / 2 := by
    intro U V; rw [hT.mid]; constructor <;> simp [midpoint_eq_smul_add] <;> ring
  have sec : ∀ {X P}, Second X P S N → Second (T X) (T P) (T S) (T N) := by
    intro X P ⟨h1, h2, h3⟩
    exact ⟨(hT.dist ..).2 h1, (hT.onLine ..).2 h2, fun h => (hT.perp ..).2 (h3 (by rwa [hT.inj] at h))⟩
  subst hMa hMb hMc
  have := core (A := T A) (B := T B) (C := T C) (H := T H) eO ((hT.cr_ne ..).2 tri) (by rwa [hT.dist, hT.dist])
    ⟨(hT.dist ..).2 hO.1, (hT.dist ..).2 hO.2⟩ ⟨(hT.perp ..).2 hH.1, (hT.perp ..).2 hH.2.1, (hT.perp ..).2 hH.2.2⟩
    (mid B C) (mid C A) (mid A B) ⟨(hT.dist ..).2 hN.1, (hT.dist ..).2 hN.2⟩ ((hT.onLine ..).2 hS)
    (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) (by rwa [Ne, hT.inj]) (sec hX) (sec hY) (sec hZ)
  obtain ⟨g1, g2⟩ := this
  refine ⟨fun h => g1 (by rw [h]), ?_⟩
  rcases g2 with ⟨K, a, b, c⟩ | ⟨a, b, c⟩
  · obtain ⟨K, rfl⟩ := hT.sur K
    exact Or.inl ⟨K, (hT.onLine ..).1 a, (hT.onLine ..).1 b, (hT.onLine ..).1 c⟩
  · exact Or.inr ⟨(hT.para ..).1 a, (hT.para ..).1 b, (hT.para ..).1 c⟩

#print axioms tst2015_p6
