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

/-- `I` is the center of the excircle of `ABC` that touches the side `AB` (at `F`) and the lines `BC`, `CA` at `D`, `E`:
`I` is beyond `AB` and inside the angle at `C`, `D`, `E`, `F` are its feet on the side lines, and `ID = IE = IF`. -/
def Exc (I D E F A B C : Pt) : Prop :=
  (cr A B A I * cr A B A C < 0 ∧ 0 < cr B C B I * cr B C B A ∧ 0 < cr C A C I * cr C A C B) ∧
    Foot D I B C ∧ Foot E I C A ∧ Foot F I A B ∧ dist I D = dist I E ∧ dist I E = dist I F

lemma Sim.exc {T : Pt → Pt} {k : ℝ} (h : Sim T k) (I D E F A B C : Pt) :
    Exc (T I) (T D) (T E) (T F) (T A) (T B) (T C) ↔ Exc I D E F A B C := by
  have hk : 0 < k * k := mul_pos h.pos h.pos
  have e : ∀ x y, 0 < k * x * (k * y) ↔ 0 < x * y := fun x y => by
    rw [show k * x * (k * y) = (k * k) * (x * y) by ring, mul_pos_iff_of_pos_left hk]
  simp only [Exc, h.foot, h.dist, h.opp]
  simp only [h.cr, e]

/-- Coordinates of a triangle in terms of the center `(v, r)` of the excircle at side `AB` when `A = (0,0)`, `B = (1,0)`. -/
lemma exc_frame {A B C I D E F : Pt} (eA : A = !₂[0, 0]) (eB : B = !₂[1, 0]) (h : Exc I D E F A B C) :
    ∃ v r : ℝ, 0 < v ∧ v < 1 ∧ r ≠ 0 ∧ v * (1 - v) - r ^ 2 < 0 ∧ I = !₂[v, r] ∧ F = !₂[v, 0] ∧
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
  have M0' : M < 0 := by
    have h1 := mul_neg_of_pos_of_neg M2 i1
    have h2 : 0 < 2 * r ^ 2 * f0 * (1 - f0) := by positivity
    have h3 : M ^ 2 * (r * q) = 2 * r ^ 2 * f0 * (1 - f0) * M := by
      have : M ^ 2 * (r * q) = r * M * (q * M) := by ring
      rw [this, qM]; ring
    rw [h3] at h1
    exact neg_of_mul_neg_right h1 h2.le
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

/-- The touch points of the incircle and of the excircle on a side are symmetric about the midpoint of the side. -/
lemma exc_touch {A B C I D E F J D' E' F' : Pt} (h : Incircle I D E F A B C) (h' : Exc J D' E' F' A B C) :
    F' 0 = A 0 + B 0 - F 0 ∧ F' 1 = A 1 + B 1 - F 1 := by
  have hne : A ≠ B := by rintro rfl; have := h.1.1; simp [cr] at this
  obtain ⟨T, k, hT, eA, eB⟩ := frame A B hne
  have key : T F' = !₂[1 - T F 0, 0] ∧ T F 1 = 0 := by
    replace h := (hT.incircle ..).2 h
    replace h' := (hT.exc ..).2 h'
    generalize T A = A at *
    generalize T B = B at *
    generalize T C = C at *
    obtain ⟨v, r, v0, v1, r0, M0, i1, i2, i3, i4, i5⟩ := inc_frame eA eB h
    obtain ⟨w, s, w0, w1, s0, N0, j1, j2, j3, j4, j5⟩ := exc_frame eA eB h'
    have k1 : dist A C - dist B C = 2 * v - 1 := by
      have b0 : 0 < 1 - v := by linarith
      have a1 : dist A C = (v ^ 2 + r ^ 2) * (1 - v) / (v * (1 - v) - r ^ 2) := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq, eA, i3]
        simp; field_simp; ring
      have a2 : dist B C = ((1 - v) ^ 2 + r ^ 2) * v / (v * (1 - v) - r ^ 2) := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq, eB, i3]
        simp; field_simp; ring
      rw [a1, a2]; field_simp; ring
    have k2 : dist A C - dist B C = 1 - 2 * w := by
      have b0 : 0 < 1 - w := by linarith
      obtain ⟨N, hN⟩ : ∃ N, N = s ^ 2 - w * (1 - w) := ⟨_, rfl⟩
      have N0' : 0 < N := by linarith
      rw [show w * (1 - w) - s ^ 2 = -N by linarith] at j3
      have a1 : dist A C = (w ^ 2 + s ^ 2) * (1 - w) / N := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq, eA, j3]
        simp; field_simp; ring
      have a2 : dist B C = ((1 - w) ^ 2 + s ^ 2) * w / N := by
        rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq, eB, j3]
        simp; field_simp; rw [hN]; ring
      rw [a1, a2]; field_simp; rw [hN]; ring
    rw [i2, j2]
    exact ⟨by rw [show w = 1 - v by linarith]; simp, by simp⟩
  have e : ∀ R', dot (T A) (T F') (T A) R' = dot (T F) (T B) (T A) R' := by
    intro R'; rw [key.1]; simp [dot, eA, eB, key.2]
  have k0 := e (T !₂[A 0 + 1, A 1])
  have k1 := e (T !₂[A 0, A 1 + 1])
  rw [hT.dot, hT.dot] at k0 k1
  have k0 := mul_left_cancel₀ hT.pos.ne' k0
  have k1 := mul_left_cancel₀ hT.pos.ne' k1
  simp [dot] at k0 k1
  exact ⟨by linarith, by linarith⟩


/-- A line through a point of a circle meets the circle in at most one other point. -/
lemma chord_unique {O A Q M N : Pt} (hq : A ≠ Q) (h1 : OnLine M A Q) (h2 : OnLine N A Q) (hM : M ≠ A) (hN : N ≠ A)
    (d1 : dist O M = dist O A) (d2 : dist O N = dist O A) : M = N := by
  have hn : 0 < (A 0 - Q 0) ^ 2 + (A 1 - Q 1) ^ 2 := by rw [← dist_sq]; have := dist_pos.2 hq; positivity
  have par : ∀ X : Pt, OnLine X A Q → X ≠ A → dist O X = dist O A → ∃ t, X 0 = A 0 + t * (Q 0 - A 0) ∧ X 1 = A 1 + t * (Q 1 - A 1) ∧
      t * ((A 0 - Q 0) ^ 2 + (A 1 - Q 1) ^ 2) = 2 * ((Q 0 - A 0) * (O 0 - A 0) + (Q 1 - A 1) * (O 1 - A 1)) := by
    intro X h hX d
    rw [dist_eq_iff] at d
    simp only [OnLine, cr] at h
    obtain ⟨t, ht⟩ : ∃ t, t = ((Q 0 - A 0) * (X 0 - A 0) + (Q 1 - A 1) * (X 1 - A 1)) / ((A 0 - Q 0) ^ 2 + (A 1 - Q 1) ^ 2) := ⟨_, rfl⟩
    have h0 : X 0 = A 0 + t * (Q 0 - A 0) := by rw [ht]; field_simp; linear_combination (-(Q 1 - A 1)) * h
    have h1 : X 1 = A 1 + t * (Q 1 - A 1) := by rw [ht]; field_simp; linear_combination (Q 0 - A 0) * h
    have t0 : t ≠ 0 := by rintro rfl; exact hX (pt_ext (by rw [h0]; ring) (by rw [h1]; ring))
    refine ⟨t, h0, h1, ?_⟩
    apply mul_left_cancel₀ t0; rw [h0, h1] at d; linear_combination d
  obtain ⟨s, s0, s1, s2⟩ := par M h1 hM d1
  obtain ⟨t, t0, t1, t2⟩ := par N h2 hN d2
  have : s = t := by apply mul_right_cancel₀ hn.ne'; rw [s2, t2]
  exact pt_ext (by rw [s0, t0, this]) (by rw [s1, t1, this])

/-- Two different circles have at most two common points. -/
lemma circles_unique {O U M S T : Pt} (hou : O ≠ U) (hS : S ≠ M) (hT : T ≠ M) (s1 : dist O S = dist O M)
    (s2 : dist U S = dist U M) (t1 : dist O T = dist O M) (t2 : dist U T = dist U M) : S = T := by
  have e : ∀ X : Pt, dist O X = dist O M → dist U X = dist U M →
      OnLine X M !₂[M 0 - (O 1 - U 1), M 1 + (O 0 - U 0)] := by
    intro X h1 h2
    rw [dist_eq_iff] at h1 h2
    simp [OnLine, cr]; linear_combination (1 / 2) * h1 - (1 / 2) * h2
  refine chord_unique (O := O) (A := M) ?_ (e S s1 s2) (e T t1 t2) hS hT s1 t1
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp at h0 h1
  exact hou (pt_ext (by linarith) (by linarith))

lemma core (A B C O I X Y D J P Q E K M U T : Pt) (eB : B = !₂[0, 0]) (eC : C = !₂[1, 0]) (hs : dist A B ≠ dist A C)
    (hI : Incircle I D X Y A B C) (hJ : Exc J P Q E B C A) (hE : E 0 = B 0 + C 0 - D 0 ∧ E 1 = B 1 + C 1 - D 1)
    (o1 : dist O A = dist O B) (o2 : dist O A = dist O C) (hK : OnLine K A I ∧ OnLine K B C)
    (hM : OnLine M A I ∧ dist O M = dist O A ∧ M ≠ A) (u1 : dist U D = dist U K) (u2 : dist U D = dist U M)
    (hT : dist O T = dist O A ∧ dist U T = dist U D ∧ T ≠ M) :
    ∃ S, dist U S = dist U D ∧ dist J S = dist J E ∧ OnLine S A T := by
  obtain ⟨v, r, v0, v1, r0, W0, i1, i2, i3, i4, i5⟩ := inc_frame eB eC hI.rot
  obtain ⟨w, s, w0, w1, s0, N0, j1, j2, j3, j4, j5⟩ := exc_frame eB eC hJ
  have v1' : 0 < 1 - v := by linarith
  have X0 : 0 < v ^ 2 + r ^ 2 := by positivity
  have Y0 : 0 < (1 - v) ^ 2 + r ^ 2 := by positivity
  have G0 : 0 < v * (1 - v) + r ^ 2 := by positivity
  have hw : w = 1 - v := by have := hE.1; rw [eB, eC, i2, j2] at this; simpa using this
  subst hw
  have hs' : s = -(v * (1 - v) / r) := by
    have h := congrFun (congrArg WithLp.ofLp (i3.symm.trans j3)) 1
    simp at h
    have N0' := N0.ne
    rw [div_eq_div_iff W0.ne' (by simpa using N0')] at h
    have h1 : (s - r) * (v * (1 - v) + r * s) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero v0.ne' v1'.ne')); linear_combination -h
    have h2 := (mul_eq_zero.1 h1).resolve_left (by
      intro h; rw [show s = r by linarith] at N0; linarith)
    field_simp; linear_combination h2
  have hd : 2 * v - 1 ≠ 0 := by
    intro hd
    apply hs
    have hv : v = 1 / 2 := by linarith
    rw [dist_eq_iff, i3, eB, eC, hv]
    have : (1 : ℝ) / 2 * (1 - 1 / 2) - r ^ 2 ≠ 0 := by rw [← hv]; exact W0.ne'
    have e : ((1 / 2 : ℝ) ^ 2 - r ^ 2) * (1 - 1 / 2) / (1 / 2 * (1 - 1 / 2) - r ^ 2) = 1 / 2 := by rw [div_eq_iff this]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e]; ring
  obtain ⟨W, hW⟩ : ∃ W, W = v * (1 - v) - r ^ 2 := ⟨_, rfl⟩
  rw [← hW] at W0 i3
  have hA0 : A 0 = (v ^ 2 - r ^ 2) * (1 - v) / W := by rw [i3]; simp
  have hA1 : A 1 = 2 * r * v * (1 - v) / W := by rw [i3]; simp
  have G0' := G0.ne'
  have k0 : 0 < (2 * v - 1) ^ 2 + 4 * r ^ 2 := by positivity
  have eA0 : W * A 0 = (v ^ 2 - r ^ 2) * (1 - v) := by rw [hA0]; field_simp
  have eA1 : W * A 1 = 2 * r * v * (1 - v) := by rw [hA1]; field_simp
  have ai0 : W * (A 0 - v) = r ^ 2 * (2 * v - 1) := by linear_combination eA0 - v * hW
  have ai1 : W * (A 1 - r) = r * (v * (1 - v) + r ^ 2) := by linear_combination eA1 - r * hW
  have hAI : A ≠ I := by
    intro h; rw [h, i1] at ai1; simp at ai1
    rcases ai1 with h | h
    · exact r0 h
    · linarith
  -- the circumcenter
  have hO : O = !₂[1 / 2, ((v * (1 - v) - r ^ 2) ^ 2 - r ^ 2) / (-(4 * r * W))] := by
    rw [dist_eq_iff] at o1 o2
    rw [eB] at o1; rw [eC] at o2; simp at o1 o2
    have h0 : O 0 = 1 / 2 := by linarith
    refine pt_ext (by simpa using h0) ?_
    have h1 : 2 * (O 1) * A 1 = A 0 ^ 2 + A 1 ^ 2 - A 0 := by rw [h0] at o1; linear_combination -o1
    have h2 : A 1 ≠ 0 := by
      intro h; rw [h] at eA1; have := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero r0) v0.ne') v1'.ne'
      apply this; linarith
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h2)
    rw [show 2 * A 1 * O 1 = 2 * O 1 * A 1 by ring, h1, hA0, hA1]; simp; field_simp; rw [hW]; ring
  have hM' : M = !₂[1 / 2, -(W / (2 * r))] := by
    refine chord_unique (O := O) hAI hM.1 ?_ hM.2.2 ?_ hM.2.1 ?_
    · rw [i1]; simp only [OnLine, cr, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply mul_left_cancel₀ (pow_ne_zero 2 W0.ne')
      have : W ^ 2 * ((v - A 0) * (-(W / (2 * r)) - A 1) - (r - A 1) * (1 / 2 - A 0))
        = -(W * (A 0 - v)) * (-(W * (W / (2 * r))) - W * A 1) + (W * (A 1 - r)) * (W * (1 / 2) - W * A 0) := by ring
      rw [this, ai0, ai1, eA0, eA1, hW]; field_simp; ring
    · intro h
      have h1 : -(W / (2 * r)) = A 1 := by simpa using congrFun (congrArg WithLp.ofLp h) 1
      have h2 : 0 < W * (r * A 1) := by rw [show W * (r * A 1) = r * (W * A 1) by ring, eA1, show r * (2 * r * v * (1 - v)) = 2 * r ^ 2 * v * (1 - v) by ring]; positivity
      rw [← h1, show W * (r * -(W / (2 * r))) = -(W ^ 2 / 2) by field_simp] at h2
      have : 0 < W ^ 2 / 2 := by positivity
      linarith
    · rw [o1, dist_eq_iff, hO, eB]; simp; field_simp; rw [hW]; ring
  have hK' : K = !₂[v - r ^ 2 * (2 * v - 1) / (v * (1 - v) + r ^ 2), 0] := by
    obtain ⟨k1, k2⟩ := hK
    rw [eB, eC] at k2; rw [i1] at k1
    simp [OnLine, cr] at k1 k2
    refine pt_ext ?_ (by simpa using k2)
    rw [k2] at k1
    have : (K 0 - v) * (v * (1 - v) + r ^ 2) = -(r ^ 2 * (2 * v - 1)) := by
      apply mul_left_cancel₀ r0
      linear_combination W * k1 + (K 0 - v) * (-1) * ai1 - r * ai0
    have : K 0 - v = -(r ^ 2 * (2 * v - 1)) / (v * (1 - v) + r ^ 2) := by rw [eq_div_iff G0.ne']; exact this
    simp; rw [neg_div] at this; linarith
  have hU : U = !₂[(r ^ 2 - 2 * v ^ 3 + 2 * v ^ 2) / (2 * (v * (1 - v) + r ^ 2)),
      (r ^ 4 - 4 * r ^ 2 * v ^ 2 + 4 * r ^ 2 * v - r ^ 2 - v ^ 4 + 2 * v ^ 3 - v ^ 2) / (4 * r * (v * (1 - v) + r ^ 2))] := by
    rw [dist_eq_iff, i2] at u1 u2
    rw [hK'] at u1; rw [hM'] at u2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at u1 u2
    obtain ⟨g, hg⟩ : ∃ g, g = r ^ 2 * (2 * v - 1) / (v * (1 - v) + r ^ 2) := ⟨_, rfl⟩
    rw [← hg] at u1
    have g0 : g ≠ 0 := by rw [hg]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 r0) hd) G0.ne'
    have h0 : U 0 = v - g / 2 := by apply mul_left_cancel₀ g0; linear_combination (-1 / 2) * u1
    have h0' : U 0 = (r ^ 2 - 2 * v ^ 3 + 2 * v ^ 2) / (2 * (v * (1 - v) + r ^ 2)) := by rw [h0, hg]; field_simp; ring
    refine pt_ext (by rw [h0']; simp) ?_
    have h1 : U 1 * (W / r) = (v - 1 / 2) * (1 / 2 + v - 2 * U 0) - (W / (2 * r)) ^ 2 := by
      have : W / r = 2 * (W / (2 * r)) := by field_simp
      rw [this]; linear_combination -u2
    apply mul_right_cancel₀ (div_ne_zero W0.ne' r0)
    rw [h1, h0']; simp; field_simp; rw [hW]; ring
  have hT' : T = !₂[(2 * r ^ 2 * v + r ^ 2 + 2 * v ^ 3 - v ^ 2) / ((2 * v - 1) ^ 2 + 4 * r ^ 2), -(2 * r * W / ((2 * v - 1) ^ 2 + 4 * r ^ 2))] := by
    refine circles_unique (O := O) (U := U) (M := M) ?_ hT.2.2 ?_ (hT.1.trans hM.2.1.symm) (hT.2.1.trans u2) ?_ ?_
    · rintro rfl
      have h := (hM.2.1.symm.trans u2.symm).symm.trans o1
      rw [dist_eq_iff, i2, eB, hO] at h
      simp at h
      exact mul_ne_zero v0.ne' v1'.ne' (by linear_combination -h)
    · rw [hM']; apply ne0; simp
      intro h
      rw [div_eq_iff k0.ne'] at h
      have : (2 * v - 1) * (2 * r ^ 2 + 2 * v ^ 2 - 2 * v + 1) = 0 := by linear_combination 2 * h
      have h3 : 0 < 2 * r ^ 2 + 2 * v ^ 2 - 2 * v + 1 := by nlinarith [sq_nonneg (v - 1 / 2), sq_nonneg r]
      exact mul_ne_zero hd h3.ne' this
    · rw [hM.2.1, o1, dist_eq_iff, hO, eB]; simp; field_simp; rw [hW]; ring
    · rw [← u2, dist_eq_iff, hU, i2]; simp; field_simp; rw [hW]; ring
  refine ⟨!₂[(1 - v) * (r ^ 4 + 6 * r ^ 2 * v ^ 2 - 4 * r ^ 2 * v + r ^ 2 - 3 * v ^ 4 + 4 * v ^ 3 - v ^ 2) / ((v ^ 2 + r ^ 2) * ((1 - v) ^ 2 + r ^ 2)),
    -(2 * r * v * (1 - v) * (2 * v - 1) ^ 2 / ((v ^ 2 + r ^ 2) * ((1 - v) ^ 2 + r ^ 2)))], ?_, ?_, ?_⟩
  · rw [dist_eq_iff, hU, i2]; simp; field_simp; ring
  · rw [dist_eq_iff, j1, j2, hs']; simp; field_simp; ring
  · simp only [OnLine, cr, hA0, hA1, hT']; simp; field_simp; rw [hW]; ring

/-- USA TST 2016 Problem 2.
`ABC` is a triangle with `AB ≠ AC` (only this part of "scalene" is used), circumcenter `O`, incenter `I`; the incircle touches
`BC` at `D`. The bisector `AI` meets `BC` at `K` and the circumcircle at `M ≠ A`. `J` is the center of the `A`-excircle, which touches
`BC` at `E`. `U` is the center of the circle `DKM`, and `T ≠ M` is its second common point with the circumcircle. `S₁`, `S₂`
are the common points of circle `DKM` and the `A`-excircle (all of them; `S₁ = S₂` is allowed). Then line `AT` passes through
`S₁` or `S₂`. -/
theorem tst2016_p2 (A B C O I X Y D J P Q E K M U T S1 S2 : Pt) (hs : dist A B ≠ dist A C)
    (hI : Incircle I D X Y A B C) (hJ : Exc J P Q E B C A) (o1 : dist O A = dist O B) (o2 : dist O A = dist O C)
    (hK : OnLine K A I ∧ OnLine K B C) (hM : OnLine M A I ∧ dist O M = dist O A ∧ M ≠ A)
    (u1 : dist U D = dist U K) (u2 : dist U D = dist U M)
    (hT : dist O T = dist O A ∧ dist U T = dist U D ∧ T ≠ M)
    (hS : ∀ X, (dist U X = dist U D ∧ dist J X = dist J E) ↔ (X = S1 ∨ X = S2)) :
    OnLine S1 A T ∨ OnLine S2 A T := by
  have hE := exc_touch hI.rot hJ
  have bc : B ≠ C := by rintro rfl; have := hI.1.2.1; simp [cr] at this
  obtain ⟨V, k, hV, eB, eC⟩ := frame B C bc
  have hE' : V E 0 = V B 0 + V C 0 - V D 0 ∧ V E 1 = V B 1 + V C 1 - V D 1 := by
    have h : midpoint ℝ E D = midpoint ℝ B C := by
      apply pt_ext <;> simp [midpoint_eq_smul_add] <;> [linarith [hE.1]; linarith [hE.2]]
    have h2 := hV.mid E D
    rw [h, hV.mid] at h2
    have g0 := congrFun (congrArg WithLp.ofLp h2) 0
    have g1 := congrFun (congrArg WithLp.ofLp h2) 1
    simp [midpoint_eq_smul_add] at g0 g1
    constructor <;> linarith
  obtain ⟨S, s1, s2, s3⟩ := core (V A) (V B) (V C) (V O) (V I) (V X) (V Y) (V D) (V J) (V P) (V Q) (V E) (V K) (V M) (V U) (V T)
    eB eC (by rwa [Ne, hV.dist]) ((hV.incircle ..).2 hI) ((hV.exc ..).2 hJ) hE' ((hV.dist ..).2 o1) ((hV.dist ..).2 o2)
    ⟨(hV.onLine ..).2 hK.1, (hV.onLine ..).2 hK.2⟩ ⟨(hV.onLine ..).2 hM.1, (hV.dist ..).2 hM.2.1, by rw [Ne, hV.inj]; exact hM.2.2⟩
    ((hV.dist ..).2 u1) ((hV.dist ..).2 u2) ⟨(hV.dist ..).2 hT.1, (hV.dist ..).2 hT.2.1, by rw [Ne, hV.inj]; exact hT.2.2⟩
  obtain ⟨S, rfl⟩ := hV.sur S
  rw [hV.dist] at s1 s2
  rw [hV.onLine] at s3
  rcases (hS S).1 ⟨s1, s2⟩ with rfl | rfl
  · exact Or.inl s3
  · exact Or.inr s3

#print axioms tst2016_p2
