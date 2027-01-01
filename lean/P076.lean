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

/-- The numbers of the figure: `p1 = AB·AP`, `p2 = BA·BP`, `q1 = BC·BP`, `q2 = CB·CP`, `r1 = CA·CP`, `r2 = AC·AP` (dot products),
`Sa, Sb, Sc, S` twice the areas of `PBC, PCA, PAB, ABC`, `dA = AB·AC` and so on, `a2 = BC²` and so on, `ma = AP²` and so on. -/
structure SixAng (p1 p2 q1 q2 r1 r2 Sa Sb Sc S dA dB dC ma mb mc : ℝ) : Prop where
  Sa0 : 0 < Sa
  Sb0 : 0 < Sb
  Sc0 : 0 < Sc
  dA0 : 0 < dA
  dB0 : 0 < dB
  dC0 : 0 < dC
  sum : Sa + Sb + Sc = S
  SS : S ^ 2 = dA * dB + dB * dC + dC * dA
  A1 : p1 * r2 - Sc * Sb = ma * dA
  A2 : p1 * Sb + Sc * r2 = ma * S
  B1 : q1 * p2 - Sa * Sc = mb * dB
  B2 : q1 * Sc + Sa * p2 = mb * S
  C1 : r1 * q2 - Sb * Sa = mc * dC
  C2 : r1 * Sa + Sb * q2 = mc * S
  n1 : p1 ^ 2 + Sc ^ 2 = ma * (dA + dB)
  n2 : r2 ^ 2 + Sb ^ 2 = ma * (dC + dA)
  n3 : q1 ^ 2 + Sa ^ 2 = mb * (dB + dC)
  n4 : p2 ^ 2 + Sc ^ 2 = mb * (dA + dB)
  n5 : r1 ^ 2 + Sb ^ 2 = mc * (dC + dA)
  n6 : q2 ^ 2 + Sa ^ 2 = mc * (dB + dC)
  t1 : p1 * S = dA * Sc + (dA + dB) * Sb
  t2 : r2 * S = dA * Sb + (dC + dA) * Sc
  t3 : q1 * S = dB * Sa + (dB + dC) * Sc
  t4 : p2 * S = dB * Sc + (dA + dB) * Sa
  t5 : r1 * S = dC * Sb + (dC + dA) * Sa
  t6 : q2 * S = dC * Sa + (dB + dC) * Sb

namespace SixAng
variable {p1 p2 q1 q2 r1 r2 Sa Sb Sc S dA dB dC ma mb mc : ℝ} (h : SixAng p1 p2 q1 q2 r1 r2 Sa Sb Sc S dA dB dC ma mb mc)
include h

lemma S0 : 0 < S := by have := h.Sa0; have := h.Sb0; have := h.Sc0; have := h.sum; linarith
lemma pos : 0 < p1 ∧ 0 < p2 ∧ 0 < q1 ∧ 0 < q2 ∧ 0 < r1 ∧ 0 < r2 := by
  have s := h.S0
  have := h.Sa0; have := h.Sb0; have := h.Sc0; have := h.dA0; have := h.dB0; have := h.dC0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pos_of_mul_pos_left (by rw [h.t1]; positivity) s.le
  · exact pos_of_mul_pos_left (by rw [h.t4]; positivity) s.le
  · exact pos_of_mul_pos_left (by rw [h.t3]; positivity) s.le
  · exact pos_of_mul_pos_left (by rw [h.t6]; positivity) s.le
  · exact pos_of_mul_pos_left (by rw [h.t5]; positivity) s.le
  · exact pos_of_mul_pos_left (by rw [h.t2]; positivity) s.le

lemma m0 : 0 < ma ∧ 0 < mb ∧ 0 < mc := by
  have := h.pos.1; have := h.pos.2.1; have := h.pos.2.2.2.2.1; have := h.Sb0; have := h.Sc0
  have := h.dA0; have := h.dB0; have := h.dC0
  refine ⟨?_, ?_, ?_⟩
  · exact pos_of_mul_pos_left (by rw [← h.n1]; positivity : 0 < ma * (dA + dB)) (by positivity)
  · exact pos_of_mul_pos_left (by rw [← h.n4]; positivity : 0 < mb * (dA + dB)) (by positivity)
  · exact pos_of_mul_pos_left (by rw [← h.n5]; positivity : 0 < mc * (dC + dA)) (by positivity)

/-- The six angles have sum `π`. Written with complex numbers: `Z Z'` is a negative real number. -/
lemma six : (p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1)) * (Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2 - Sa*Sb*Sc)
      + (Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc) * (p2*q2*r2 - (Sc*Sa*r2 + Sa*Sb*p2 + Sb*Sc*q2)) = 0 ∧
    (p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1)) * (p2*q2*r2 - (Sc*Sa*r2 + Sa*Sb*p2 + Sb*Sc*q2))
      - (Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc) * (Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2 - Sa*Sb*Sc) < 0 := by
  obtain ⟨m1, m2, m3⟩ := h.m0
  have := h.dA0; have := h.dB0; have := h.dC0
  have e : ∀ a b c d e f : ℝ, a = b → c = d → e = f → a * c * e = b * d * f := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have i1 := e _ _ _ _ _ _ h.A1 h.B1 h.C1
  have i2 := e _ _ _ _ _ _ h.A1 h.B1 h.C2
  have i3 := e _ _ _ _ _ _ h.A1 h.B2 h.C1
  have i4 := e _ _ _ _ _ _ h.A2 h.B1 h.C1
  have i5 := e _ _ _ _ _ _ h.A2 h.B2 h.C1
  have i6 := e _ _ _ _ _ _ h.A2 h.B1 h.C2
  have i7 := e _ _ _ _ _ _ h.A1 h.B2 h.C2
  have i8 := e _ _ _ _ _ _ h.A2 h.B2 h.C2
  constructor
  · linear_combination i2 + i3 + i4 - i8 - ma * mb * mc * S * h.SS
  · have : (p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1)) * (p2*q2*r2 - (Sc*Sa*r2 + Sa*Sb*p2 + Sb*Sc*q2))
      - (Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc) * (Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2 - Sa*Sb*Sc)
      = -(ma * mb * mc * ((dA + dB) * (dB + dC) * (dC + dA))) := by
      linear_combination i1 - i5 - i6 - i7 - ma * mb * mc * (dA + dB + dC) * h.SS
    rw [this, neg_lt_zero]; positivity

/-- If the first three angles have sum 90 degrees, so do the other three, and the sums of the tangents can be compared. -/
lemma other (hR : p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1) = 0) :
    p2*q2*r2 - (Sc*Sa*r2 + Sa*Sb*p2 + Sb*Sc*q2) = 0 ∧
      Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc = Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2 - Sa*Sb*Sc := by
  obtain ⟨h1, h2⟩ := h.six
  have e : ∀ a b c d e f : ℝ, a = b → c = d → e = f → a * c * e = b * d * f := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have i1 := e _ _ _ _ _ _ h.n1 h.n3 h.n5
  have i2 := e _ _ _ _ _ _ h.n4 h.n6 h.n2
  rw [hR] at h1 h2
  have n1 : (p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1)) ^ 2 + (Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc) ^ 2
      = (p2*q2*r2 - (Sc*Sa*r2 + Sa*Sb*p2 + Sb*Sc*q2)) ^ 2 + (Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2 - Sa*Sb*Sc) ^ 2 := by
    linear_combination i1 - i2
  rw [hR] at n1
  generalize Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc = X at *
  generalize Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2 - Sa*Sb*Sc = Y at *
  generalize p2*q2*r2 - (Sc*Sa*r2 + Sa*Sb*p2 + Sb*Sc*q2) = R at *
  have xy : 0 < X * Y := by linarith
  have R0 : R = 0 := by
    have : X * R = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul xy.ne')
  refine ⟨R0, ?_⟩
  rw [R0] at n1
  have : (X - Y) * (X + Y) = 0 := by linear_combination n1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · rw [show X = -Y by linarith] at xy; nlinarith [sq_nonneg Y]

/-- The six orders of the tangents. -/
lemma orders (hR : p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1) = 0) (hN : p1*q1*r1 = p2*q2*r2) (sc1 : dA ≠ dB) (sc2 : dB ≠ dC)
    (sc3 : dC ≠ dA) :
    (Sb * p1 = Sc * r2 ∧ Sc * q1 = Sa * p2 ∧ Sa * r1 = Sb * q2) ∨ (p1 = p2 ∧ q1 = q2 ∧ r1 = r2) ∨
      (Sb * S = r1 * dA ∧ Sc * S = p1 * dB ∧ Sa * S = q1 * dC) := by
  obtain ⟨o1, o2⟩ := h.other hR
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h.pos
  obtain ⟨m1, m2, m3⟩ := h.m0
  have := h.Sa0; have := h.Sb0; have := h.Sc0; have := h.S0
  obtain ⟨u, hu⟩ : ∃ x, x = Sc / p1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ x, x = Sa / q1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x, x = Sb / r1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ x, x = Sb / r2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ x, x = Sc / p2 := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ x, x = Sa / q2 := ⟨_, rfl⟩
  have e2 : u * v + v * w + w * u = 1 := by
    rw [hu, hv, hw]; field_simp; linarith
  have e2' : u' * v' + v' * w' + w' * u' = 1 := by
    rw [hu', hv', hw']; field_simp; linarith
  have e3 : u * v * w = u' * v' * w' := by
    rw [hu, hv, hw, hu', hv', hw']
    rw [show Sc / p1 * (Sa / q1) * (Sb / r1) = Sa * Sb * Sc / (p1 * q1 * r1) by field_simp,
      show Sb / r2 * (Sc / p2) * (Sa / q2) = Sa * Sb * Sc / (p2 * q2 * r2) by field_simp, hN]
  have e1 : u + v + w = u' + v' + w' := by
    rw [hu, hv, hw, hu', hv', hw']
    rw [show Sc / p1 + Sa / q1 + Sb / r1 = (Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1) / (p1 * q1 * r1) by field_simp,
      show Sb / r2 + Sc / p2 + Sa / q2 = (Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2) / (p2 * q2 * r2) by field_simp; ring, hN]
    congr 1; linarith
  -- tangents of the angles of the triangle
  have tA : S * (1 - u * u') = dA * (u + u') := by
    rw [hu, hu']; field_simp; linear_combination S * h.A1 - dA * h.A2
  have tB : S * (1 - v * v') = dB * (v + v') := by
    rw [hv, hv']; field_simp; linear_combination S * h.B1 - dB * h.B2
  have tC : S * (1 - w * w') = dC * (w + w') := by
    rw [hw, hw']; field_simp; linear_combination S * h.C1 - dC * h.C2
  have u0 : 0 < u := by rw [hu]; positivity
  have v0 : 0 < v := by rw [hv]; positivity
  have w0 : 0 < w := by rw [hw]; positivity
  have fin : ∀ x y a b : ℝ, x + y = a + b → x * y = a * b → x = a ∧ y = b ∨ x = b ∧ y = a := by
    intro x y a b h1 h2
    have : (x - a) * (x - b) = 0 := by linear_combination -h2 + x * h1
    rcases mul_eq_zero.1 this with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have cub : (u' - u) * (u' - v) * (u' - w) = 0 := by
    linear_combination (-u' ^ 2) * e1 + u' * (e2 - e2') - e3
  rcases mul_eq_zero.1 cub with hc | hc
  · rcases mul_eq_zero.1 hc with hc | hc
    · have c1 : u' = u := by linarith
      rw [c1] at tA e1 e3
      rcases fin v' w' v w (by linarith) (by apply mul_left_cancel₀ u0.ne'; linear_combination -e3) with ⟨c2, c3⟩ | ⟨c2, c3⟩
      · left
        rw [hu', hu, div_eq_div_iff k6.ne' k1.ne'] at c1
        rw [hv', hv, div_eq_div_iff k2.ne' k3.ne'] at c2
        rw [hw', hw, div_eq_div_iff k4.ne' k5.ne'] at c3
        exact ⟨c1, c2, c3⟩
      · exfalso; apply sc2; rw [c2] at tB; rw [c3] at tC
        apply mul_right_cancel₀ (add_pos v0 w0).ne'; linear_combination tC - tB
    · have c1 : u' = v := by linarith
      rw [c1] at tA e1 e3
      rcases fin v' w' u w (by linarith) (by apply mul_left_cancel₀ v0.ne'; linear_combination -e3) with ⟨c2, c3⟩ | ⟨c2, c3⟩
      · exfalso; apply sc1; rw [c2] at tB
        apply mul_right_cancel₀ (add_pos u0 v0).ne'; linear_combination tB - tA
      · right; right
        rw [c2] at tB; rw [c3] at tC
        have f1 : S * w = dA := by
          apply mul_right_cancel₀ (add_pos u0 v0).ne'; linear_combination tA + S * e2
        have f2 : S * u = dB := by
          apply mul_right_cancel₀ (add_pos v0 w0).ne'; linear_combination tB + S * e2
        have f3 : S * v = dC := by
          apply mul_right_cancel₀ (add_pos u0 w0).ne'; linear_combination tC + S * e2
        rw [hw] at f1; rw [hu] at f2; rw [hv] at f3
        rw [← f1, ← f2, ← f3]; refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · have c1 : u' = w := by linarith
    rw [c1] at tA e1 e3
    rcases fin v' w' u v (by linarith) (by apply mul_left_cancel₀ w0.ne'; linear_combination -e3) with ⟨c2, c3⟩ | ⟨c2, c3⟩
    · right; left
      rw [hu', hw] at c1; rw [hv', hu] at c2; rw [hw', hv] at c3
      field_simp at c1 c2 c3
      exact ⟨by linarith, by linarith, by linarith⟩
    · exfalso; apply sc3; rw [c3] at tC
      apply mul_right_cancel₀ (add_pos u0 w0).ne'; linear_combination tA - tC

/-- The same tangents twice give angle sum 90 degrees. -/
lemma of_same (h1 : p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1) = p2*q2*r2 - (Sc*Sa*r2 + Sa*Sb*p2 + Sb*Sc*q2))
    (h2 : Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc = Sc*q2*r2 + Sa*p2*r2 + Sb*p2*q2 - Sa*Sb*Sc) :
    p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1) = 0 := by
  obtain ⟨k1, k2⟩ := h.six
  rw [← h1, ← h2] at k1 k2
  generalize p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1) = R at *
  generalize Sc*q1*r1 + Sa*p1*r1 + Sb*p1*q1 - Sa*Sb*Sc = X at *
  have : R * X = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · rw [h] at k2; nlinarith [mul_self_nonneg R]

lemma of_I {a b c ρ : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (ha : a ^ 2 = dB + dC) (hb : b ^ 2 = dC + dA) (hc : c ^ 2 = dA + dB)
    (s1 : Sa = ρ * a) (s2 : Sb = ρ * b) (s3 : Sc = ρ * c) :
    p1*q1*r1 = p2*q2*r2 ∧ p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1) = 0 := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h.pos
  have t : ∀ p r x y m, 0 < p → 0 < r → 0 < x → 0 < y → p ^ 2 + (ρ * x) ^ 2 = m * x ^ 2 → r ^ 2 + (ρ * y) ^ 2 = m * y ^ 2 →
      p * y = r * x := by
    intro p r x y m hp hr hx hy e1 e2
    apply (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1
    linear_combination y ^ 2 * e1 - x ^ 2 * e2
  have x1 := t p1 r2 c b ma k1 k6 c0 b0 (by rw [← s3, hc]; exact h.n1) (by rw [← s2, hb]; exact h.n2)
  have x2 := t q1 p2 a c mb k3 k2 a0 c0 (by rw [← s1, ha]; exact h.n3) (by rw [← s3, hc]; exact h.n4)
  have x3 := t r1 q2 b a mc k5 k4 b0 a0 (by rw [← s2, hb]; exact h.n5) (by rw [← s1, ha]; exact h.n6)
  obtain ⟨x, hx⟩ : ∃ x, x = p1 / c := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = q1 / a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ x, x = r1 / b := ⟨_, rfl⟩
  have y1 : p1 = x * c := by rw [hx]; field_simp
  have y2 : r2 = x * b := by rw [hx]; field_simp; linarith
  have y3 : q1 = y * a := by rw [hy]; field_simp
  have y4 : p2 = y * c := by rw [hy]; field_simp; linarith
  have y5 : r1 = z * b := by rw [hz]; field_simp
  have y6 : q2 = z * a := by rw [hz]; field_simp; linarith
  constructor
  · rw [y1, y2, y3, y4, y5, y6]; ring
  · apply h.of_same <;> rw [y1, y2, y3, y4, y5, y6, s1, s2, s3] <;> ring

lemma of_H (s1 : Sb * S = r1 * dA) (s2 : Sc * S = p1 * dB) (s3 : Sa * S = q1 * dC) :
    p1*q1*r1 - (Sc*Sa*r1 + Sa*Sb*p1 + Sb*Sc*q1) = 0 := by
  have s := h.S0
  apply mul_left_cancel₀ (pow_pos s 2).ne'
  linear_combination p1 * q1 * r1 * h.SS - r1 * Sa * S * s2 - r1 * p1 * dB * s3 - p1 * Sb * S * s3 - p1 * q1 * dC * s1
    - q1 * Sc * S * s1 - q1 * r1 * dA * s2

/-- On the bisector from `A` the distances to the two sides are equal. -/
lemma bis (h1 : Sb * p1 = Sc * r2) (h2 : Sc * q1 = Sa * p2) :
    Sc ^ 2 * (dC + dA) = Sb ^ 2 * (dA + dB) ∧ Sa ^ 2 * (dA + dB) = Sc ^ 2 * (dB + dC) := by
  constructor
  · apply mul_left_cancel₀ h.m0.1.ne'
    linear_combination (-Sc ^ 2) * h.n2 + Sb ^ 2 * h.n1 - (Sb * p1 + Sc * r2) * h1
  · apply mul_left_cancel₀ h.m0.2.1.ne'
    linear_combination (-Sa ^ 2) * h.n4 + Sc ^ 2 * h.n3 - (Sc * q1 + Sa * p2) * h2
end SixAng

lemma six_of {A B C P : Pt} {e : ℝ} (he : e ^ 2 = 1) (hS : 0 < e * cr A B A C) (hP : Inside P A B C)
    (a1 : 0 < dot A B A C) (a2 : 0 < dot B A B C) (a3 : 0 < dot C A C B) :
    SixAng (dot A B A P) (dot B A B P) (dot B C B P) (dot C B C P) (dot C A C P) (dot A C A P)
      (e * cr B C B P) (e * cr C A C P) (e * cr A B A P) (e * cr A B A C) (dot A B A C) (dot B A B C) (dot C A C B)
      (dot A P A P) (dot B P B P) (dot C P C P) := by
  obtain ⟨i1, i2, i3⟩ := hP
  have e0 : e ≠ 0 := by rintro rfl; norm_num at he
  have pp : ∀ x : ℝ, 0 < x * cr A B A C → 0 < e * x := by
    intro x h
    have : 0 < (e * x) * (e * cr A B A C) := by rw [show (e * x) * (e * cr A B A C) = e ^ 2 * (x * cr A B A C) by ring, he]; linarith
    exact pos_of_mul_pos_left this hS.le
  refine ⟨pp _ (by rwa [(cr_perm A B C).1] at i2), pp _ (by rwa [(cr_perm A B C).2.1] at i3), pp _ i1, a1, a2, a3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dot, cr]
  · ring
  · linear_combination ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 * he
  · linear_combination (-((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) * ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0))) * he
  · ring
  · linear_combination (-((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) * ((C 0 - B 0) * (P 1 - B 1) - (C 1 - B 1) * (P 0 - B 0))) * he
  · ring
  · linear_combination (-((C 0 - B 0) * (P 1 - B 1) - (C 1 - B 1) * (P 0 - B 0)) * ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0))) * he
  · ring
  · linear_combination ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) ^ 2 * he
  · linear_combination ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) ^ 2 * he
  · linear_combination ((C 0 - B 0) * (P 1 - B 1) - (C 1 - B 1) * (P 0 - B 0)) ^ 2 * he
  · linear_combination ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) ^ 2 * he
  · linear_combination ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) ^ 2 * he
  · linear_combination ((C 0 - B 0) * (P 1 - B 1) - (C 1 - B 1) * (P 0 - B 0)) ^ 2 * he
  all_goals ring


/-- The altitudes of `ABC` pass through `H`. -/
def IsOrtho (H A B C : Pt) : Prop := Perp A H B C ∧ Perp B H C A ∧ Perp C H A B

/-- The condition of the problem: the feet `A₁, B₁, C₁` of the perpendiculars from `P` to the sides give three lines
`AA₁, BB₁, CC₁` through one point `X`, and `∠PAB + ∠PBC + ∠PCA = 90°`. -/
def Cond (A B C P : Pt) : Prop :=
  (∃ A1 B1 C1 X, Foot A1 P B C ∧ Foot B1 P C A ∧ Foot C1 P A B ∧ OnLine X A A1 ∧ OnLine X B B1 ∧ OnLine X C C1) ∧
    ∠ P A B + ∠ P B C + ∠ P C A = Real.pi / 2

lemma foot_eq {F P A B : Pt} (h : Foot F P A B) (hd : 0 < dot A B A B) :
    dot A B A B * (F 0 - A 0) = dot A B A P * (B 0 - A 0) ∧ dot A B A B * (F 1 - A 1) = dot A B A P * (B 1 - A 1) := by
  obtain ⟨h1, h2⟩ := h
  simp only [OnLine, Perp, cr, dot] at *
  constructor
  · linear_combination (B 0 - A 0) * h2 - (B 1 - A 1) * h1
  · linear_combination (B 1 - A 1) * h2 + (B 0 - A 0) * h1

lemma foot_ex (P A B : Pt) (hd : 0 < dot A B A B) : ∃ F, Foot F P A B := by
  refine ⟨!₂[A 0 + dot A B A P / dot A B A B * (B 0 - A 0), A 1 + dot A B A P / dot A B A B * (B 1 - A 1)], ?_, ?_⟩
  · simp [OnLine, cr]; ring
  · have : dot A B A B ≠ 0 := hd.ne'
    have k : dot A B A P / dot A B A B * dot A B A B = dot A B A P := div_mul_cancel₀ _ this
    generalize dot A B A P / dot A B A B = t at *
    simp only [Perp, dot, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linear_combination k

/-- The three lines meet at one point exactly when `p₁q₁r₁ = p₂q₂r₂` (Ceva). -/
lemma conc_iff {A B C P : Pt} (hS : cr A B A C ≠ 0) (p : 0 < dot A B A P ∧ 0 < dot B A B P ∧ 0 < dot B C B P ∧ 0 < dot C B C P ∧
      0 < dot C A C P ∧ 0 < dot A C A P) :
    (∃ A1 B1 C1 X, Foot A1 P B C ∧ Foot B1 P C A ∧ Foot C1 P A B ∧ OnLine X A A1 ∧ OnLine X B B1 ∧ OnLine X C C1) ↔
      dot A B A P * dot B C B P * dot C A C P = dot B A B P * dot C B C P * dot A C A P := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := p
  have sq : ∀ X Y : Pt, X ≠ Y → 0 < dot X Y X Y := by
    intro X Y h; have := pow_pos (dist_pos.2 h) 2; rw [dist_sq] at this; simp only [dot]; linarith
  have n1 := ne_of_cr hS
  have n2 := ne_of_cr (by rwa [(cr_perm A B C).1] : cr B C B A ≠ 0)
  have d1 := sq A B n1.1.symm
  have d2 := sq B C n2.1.symm
  have d3 := sq C A n1.2
  have s1 : dot A B A P + dot B A B P = dot A B A B := by simp only [dot]; ring
  have s2 : dot B C B P + dot C B C P = dot B C B C := by simp only [dot]; ring
  have s3 : dot C A C P + dot A C A P = dot C A C A := by simp only [dot]; ring
  have key : ∀ A1 B1 C1 X, Foot A1 P B C → Foot B1 P C A → Foot C1 P A B →
      dot B C B C * cr A A1 A X = dot B C B P * cr C A C X * (-1) + dot C B C P * cr A B A X ∧
      dot C A C A * cr B B1 B X = dot C A C P * cr A B A X * (-1) + dot A C A P * cr B C B X ∧
      dot A B A B * cr C C1 C X = dot A B A P * cr B C B X * (-1) + dot B A B P * cr C A C X := by
    intro A1 B1 C1 X f1 f2 f3
    obtain ⟨a0, a1⟩ := foot_eq f1 d2
    obtain ⟨b0, b1⟩ := foot_eq f2 d3
    obtain ⟨c0, c1⟩ := foot_eq f3 d1
    refine ⟨?_, ?_, ?_⟩
    · rw [show dot C B C P = dot B C B C - dot B C B P by linarith]
      generalize dot B C B C = m at *
      generalize dot B C B P = q at *
      simp only [cr]; linear_combination (X 1 - A 1) * a0 - (X 0 - A 0) * a1
    · rw [show dot A C A P = dot C A C A - dot C A C P by linarith]
      generalize dot C A C A = m at *
      generalize dot C A C P = q at *
      simp only [cr]; linear_combination (X 1 - B 1) * b0 - (X 0 - B 0) * b1
    · rw [show dot B A B P = dot A B A B - dot A B A P by linarith]
      generalize dot A B A B = m at *
      generalize dot A B A P = q at *
      simp only [cr]; linear_combination (X 1 - C 1) * c0 - (X 0 - C 0) * c1
  constructor
  · rintro ⟨A1, B1, C1, X, f1, f2, f3, o1, o2, o3⟩
    obtain ⟨e1, e2, e3⟩ := key A1 B1 C1 X f1 f2 f3
    rw [o1] at e1; rw [o2] at e2; rw [o3] at e3
    have hs : cr B C B X + cr C A C X + cr A B A X = cr A B A C := by simp only [cr]; ring
    have hx : cr B C B X ≠ 0 := by
      intro h; rw [h] at e2 e3 hs
      have h1 : cr A B A X = 0 := by
        have : dot C A C P * cr A B A X = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left k5.ne'
      have h2 : cr C A C X = 0 := by
        have : dot B A B P * cr C A C X = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left k2.ne'
      rw [h1, h2] at hs; apply hS; linarith
    generalize cr B C B X = x at *
    generalize cr C A C X = y at *
    generalize cr A B A X = z at *
    apply mul_right_cancel₀ hx
    linear_combination dot B C B P * dot C A C P * e3 + dot C A C P * dot B A B P * e1 + dot B A B P * dot C B C P * e2
  · intro h
    obtain ⟨A1, f1⟩ := foot_ex P B C d2
    obtain ⟨B1, f2⟩ := foot_ex P C A d3
    obtain ⟨C1, f3⟩ := foot_ex P A B d1
    obtain ⟨y, hy⟩ : ∃ y, y = dot A B A P / dot B A B P := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ y, y = dot A C A P / dot C A C P := ⟨_, rfl⟩
    have y0 : 0 < y := by rw [hy]; positivity
    have z0 : 0 < z := by rw [hz]; positivity
    have s0 : 1 + y + z ≠ 0 := by positivity
    refine ⟨A1, B1, C1, !₂[(A 0 + y * B 0 + z * C 0) / (1 + y + z), (A 1 + y * B 1 + z * C 1) / (1 + y + z)], f1, f2, f3, ?_⟩
    obtain ⟨X, hX⟩ : ∃ X : Pt, X = !₂[(A 0 + y * B 0 + z * C 0) / (1 + y + z), (A 1 + y * B 1 + z * C 1) / (1 + y + z)] := ⟨_, rfl⟩
    rw [← hX]
    have w1 : (1 + y + z) * cr B C B X = cr A B A C := by rw [hX]; simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
    have w2 : (1 + y + z) * cr C A C X = y * cr A B A C := by rw [hX]; simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
    have w3 : (1 + y + z) * cr A B A X = z * cr A B A C := by rw [hX]; simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
    obtain ⟨e1, e2, e3⟩ := key A1 B1 C1 X f1 f2 f3
    have g1 : dot B A B P * y = dot A B A P := by rw [hy]; field_simp
    have g2 : dot C A C P * z = dot A C A P := by rw [hz]; field_simp
    have g3 : dot B C B P * y = dot C B C P * z := by
      apply mul_left_cancel₀ (mul_pos k2 k5).ne'
      linear_combination dot B C B P * dot C A C P * g1 - dot B A B P * dot C B C P * g2 + h
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (mul_pos (by positivity : 0 < 1 + y + z) d2).ne'
      linear_combination (1 + y + z) * e1 - dot B C B P * w2 + dot C B C P * w3 - cr A B A C * g3
    · apply mul_left_cancel₀ (mul_pos (by positivity : 0 < 1 + y + z) d3).ne'
      linear_combination (1 + y + z) * e2 - dot C A C P * w3 + dot A C A P * w1 - cr A B A C * g2
    · apply mul_left_cancel₀ (mul_pos (by positivity : 0 < 1 + y + z) d1).ne'
      linear_combination (1 + y + z) * e3 - dot A B A P * w1 + dot B A B P * w2 + cr A B A C * g1

/-- The angle condition in the numbers of the figure. -/
lemma ang_iff {A B C P : Pt} {e : ℝ} (he : e = 1 ∨ e = -1) (n1 : B ≠ A) (n2 : C ≠ B) (n3 : A ≠ C) (m1 : P ≠ A) (m2 : P ≠ B) (m3 : P ≠ C)
    (s1 : 0 < e * cr B C B P) (s2 : 0 < e * cr C A C P) (s3 : 0 < e * cr A B A P)
    (k1 : 0 < dot A B A P) (k2 : 0 < dot B C B P) (k3 : 0 < dot C A C P) :
    ∠ P A B + ∠ P B C + ∠ P C A = Real.pi / 2 ↔ dot A B A P * dot B C B P * dot C A C P - ((e * cr A B A P) * (e * cr B C B P) * dot C A C P
      + (e * cr B C B P) * (e * cr C A C P) * dot A B A P + (e * cr C A C P) * (e * cr A B A P) * dot B C B P) = 0 := by
  have cm : ∀ X Y Z : Pt, dot X Y X Z = dot X Z X Y := by intro X Y Z; simp only [dot]; ring
  have ab : ∀ X Y Z : Pt, 0 < e * cr X Y X Z → |cr X Z X Y| = e * cr X Y X Z := by
    intro X Y Z h
    have h1 : cr X Z X Y = -cr X Y X Z := by simp only [cr]; ring
    rw [h1, abs_neg]
    rcases he with rfl | rfl
    · rw [one_mul] at *; exact abs_of_pos h
    · rw [neg_one_mul] at *; exact abs_of_neg (by linarith)
  have c1 := cos_ang P A B
  have c2 := cos_ang P B C
  have c3 := cos_ang P C A
  have t1 := sin_ang P A B m1 n1
  have t2 := sin_ang P B C m2 n2
  have t3 := sin_ang P C A m3 n3
  rw [cm] at c1 c2 c3
  rw [ab _ _ _ s3] at t1; rw [ab _ _ _ s1] at t2; rw [ab _ _ _ s2] at t3
  have q1 := (ang_acute P A B).2 (by rwa [cm])
  have q2 := (ang_acute P B C).2 (by rwa [cm])
  have q3 := (ang_acute P C A).2 (by rwa [cm])
  have z1 : 0 < ∠ P A B := by
    by_contra h
    have h : ∠ P A B = 0 := le_antisymm (not_lt.1 h) (EuclideanGeometry.angle_nonneg _ _ _)
    rw [h, Real.sin_zero] at t1
    have := div_pos s3 (mul_pos (dist_pos.2 m1.symm) (dist_pos.2 n1.symm)); linarith
  have z2 := EuclideanGeometry.angle_nonneg P B C
  have z3 := EuclideanGeometry.angle_nonneg P C A
  have co : ∠ P A B + ∠ P B C + ∠ P C A = Real.pi / 2 ↔ Real.cos (∠ P A B + ∠ P B C + ∠ P C A) = 0 := by
    constructor
    · intro h; rw [h, Real.cos_pi_div_two]
    · intro h
      rcases lt_trichotomy (∠ P A B + ∠ P B C + ∠ P C A) (Real.pi / 2) with h1 | h1 | h1
      · have := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩; linarith
      · exact h1
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith); linarith
  rw [co, Real.cos_add, Real.cos_add, Real.sin_add, c1, c2, c3, t1, t2, t3]
  have d1 := dist_pos.2 m1.symm
  have d2 := dist_pos.2 m2.symm
  have d3 := dist_pos.2 m3.symm
  have d4 := dist_pos.2 n1.symm
  have d5 := dist_pos.2 n2.symm
  have d6 := dist_pos.2 n3.symm
  generalize e * cr B C B P = Sa at *
  generalize e * cr C A C P = Sb at *
  generalize e * cr A B A P = Sc at *
  generalize dot A B A P = p at *
  generalize dot B C B P = q at *
  generalize dot C A C P = r at *
  field_simp
  constructor <;> intro h <;> linarith

lemma ortho_unique {A B C H K : Pt} (hS : cr A B A C ≠ 0) (h : IsOrtho H A B C) (k : IsOrtho K A B C) : K = H := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨k1, k2, -⟩ := k
  simp only [Perp, dot, cr] at *
  apply pt_ext
  · apply mul_left_cancel₀ hS; linear_combination (A 1 - C 1) * (k1 - h1) - (C 1 - B 1) * (k2 - h2)
  · apply mul_left_cancel₀ hS; linear_combination (C 0 - A 0) * (k1 - h1) + (C 0 - B 0) * (k2 - h2)

lemma center_unique {S A P Q R : Pt} (h : cr P Q P R ≠ 0) (h1 : dist A P = dist A Q) (h2 : dist A P = dist A R)
    (h3 : dist S P = dist S Q) (h4 : dist S P = dist S R) : S = A := by
  rw [dist_eq_iff] at *
  simp only [cr] at h
  have f1 : (S 0 - A 0) * (Q 0 - P 0) + (S 1 - A 1) * (Q 1 - P 1) = 0 := by linear_combination (h3 - h1) / 2
  have f2 : (S 0 - A 0) * (R 0 - P 0) + (S 1 - A 1) * (R 1 - P 1) = 0 := by linear_combination (h4 - h2) / 2
  apply pt_ext
  · apply mul_left_cancel₀ h; linear_combination (R 1 - P 1) * f1 - (Q 1 - P 1) * f2
  · apply mul_left_cancel₀ h; linear_combination (-(R 0 - P 0)) * f1 + (Q 0 - P 0) * f2

lemma inside_center {A B C O : Pt} (hS : cr A B A C ≠ 0) (a1 : 0 < dot A B A C) (a2 : 0 < dot B A B C) (a3 : 0 < dot C A C B)
    (h1 : dist O A = dist O B) (h2 : dist O A = dist O C) : Inside O A B C := by
  have p1 : 0 < dot A B A B := by have : dot A B A B = dot A B A C + dot B A B C := by simp only [dot]; ring
                                  linarith
  have p2 : 0 < dot B C B C := by have : dot B C B C = dot B A B C + dot C A C B := by simp only [dot]; ring
                                  linarith
  have p3 : 0 < dot C A C A := by have : dot C A C A = dot C A C B + dot A B A C := by simp only [dot]; ring
                                  linarith
  rw [dist_eq_iff] at h1 h2
  have e1 : 2 * (cr A B A O * cr A B A C) = dot A B A B * dot C A C B := by
    simp only [dot, cr]; linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * h2 - ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) * h1
  have e2 : 2 * (cr B C B O * cr B C B A) = dot B C B C * dot A B A C := by
    simp only [dot, cr]; linear_combination ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) * (-h1) - ((C 0 - B 0) * (A 0 - B 0) + (C 1 - B 1) * (A 1 - B 1)) * (h2 - h1)
  have e3 : 2 * (cr C A C O * cr C A C B) = dot C A C A * dot B A B C := by
    simp only [dot, cr]; linear_combination ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) * (h1 - h2) - ((A 0 - C 0) * (B 0 - C 0) + (A 1 - C 1) * (B 1 - C 1)) * (-h2)
  refine ⟨?_, ?_, ?_⟩
  · have := mul_pos p1 a3; linarith
  · have := mul_pos p2 a1; linarith
  · have := mul_pos p3 a2; linarith

lemma inside_ortho {A B C H : Pt} (a1 : 0 < dot A B A C) (a2 : 0 < dot B A B C) (a3 : 0 < dot C A C B)
    (h : IsOrtho H A B C) : Inside H A B C := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Perp] at h1 h2 h3
  have e1 : cr A B A H * cr A B A C = dot A B A C * dot B A B C := by
    simp only [dot, cr] at *; linear_combination (-A 0^2 - A 1^2 + 2*A 0*B 0 - B 0^2 + 2*A 1*B 1 - B 1^2)*h2 + (-A 0^2 - A 1^2 + A 0*B 0 + A 1*B 1 + A 0*C 0 - B 0*C 0 + A 1*C 1 - B 1*C 1)*h3
  have e2 : cr B C B H * cr B C B A = dot B A B C * dot C A C B := by
    simp only [dot, cr] at *; linear_combination (A 0*B 0 + A 1*B 1 - A 0*C 0 - B 0*C 0 + C 0^2 - A 1*C 1 - B 1*C 1 + C 1^2)*h1 + (B 0^2 + B 1^2 - 2*B 0*C 0 + C 0^2 - 2*B 1*C 1 + C 1^2)*h2
  have e3 : cr C A C H * cr C A C B = dot C A C B * dot A B A C := by
    simp only [dot, cr] at *; linear_combination (-A 0^2 - A 1^2 + A 0*B 0 + A 1*B 1 + 2*A 0*C 0 - B 0*C 0 - C 0^2 + 2*A 1*C 1 - B 1*C 1 - C 1^2 - A 0*H 0 + C 0*H 0 - A 1*H 1 + C 1*H 1)*h1 + (B 0*C 0 - C 0^2 + B 1*C 1 - C 1^2 - B 0*H 0 + C 0*H 0 - B 1*H 1 + C 1*H 1)*h2
  exact ⟨by rw [e1]; positivity, by rw [e2]; positivity, by rw [e3]; positivity⟩

/-- USA TST 2016 Problem 6.
`ABC` is an acute scalene triangle. The points `P` inside it for which the lines `AA₁, BB₁, CC₁` through the feet of the
perpendiculars from `P` meet at one point and `∠PAB + ∠PBC + ∠PCA = 90°` (`Cond`) are exactly the incenter `I`, the circumcenter
`O` and the orthocenter `H`, and these are three different points. -/
theorem tst2016_p6 (A B C I D E F O H : Pt) (tri : ¬Collinear ℝ ({A, B, C} : Set Pt))
    (hA : ∠ B A C < Real.pi / 2) (hB : ∠ A B C < Real.pi / 2) (hC : ∠ A C B < Real.pi / 2)
    (s1 : dist A B ≠ dist B C) (s2 : dist B C ≠ dist C A) (s3 : dist C A ≠ dist A B)
    (hI : Incircle I D E F A B C) (hO₁ : dist O A = dist O B) (hO₂ : dist O A = dist O C) (hH : IsOrtho H A B C) :
    {P : Pt | Inside P A B C ∧ Cond A B C P} = {I, O, H} ∧ I ≠ O ∧ O ≠ H ∧ H ≠ I := by
  rw [col_iff] at tri
  rw [ang_acute] at hA hB hC
  obtain ⟨e, he, hS⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * cr A B A C := by
    rcases lt_or_gt_of_ne tri with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have N := fun P (hP : Inside P A B C) => six_of he2 hS hP hA hB hC
  have n1 := ne_of_cr tri
  have n2 := ne_of_cr (by rwa [(cr_perm A B C).1] : cr B C B A ≠ 0)
  have ea := dist_sq B C
  have eb := dist_sq C A
  have ec := dist_sq A B
  have a0 := dist_pos.2 n2.1.symm
  have b0 := dist_pos.2 n1.2
  have c0 := dist_pos.2 n1.1.symm
  have sc1 : dot A B A C ≠ dot B A B C := by
    intro h; apply s2; rw [dist_eq_iff]; simp only [dot] at h; linear_combination -h
  have sc2 : dot B A B C ≠ dot C A C B := by
    intro h; apply s3; rw [dist_eq_iff]; simp only [dot] at h; linear_combination -h
  have sc3 : dot C A C B ≠ dot A B A C := by
    intro h; apply s1; rw [dist_eq_iff]; simp only [dot] at h; linear_combination -h
  have cond : ∀ P, Inside P A B C → (Cond A B C P ↔ (dot A B A P * dot B C B P * dot C A C P = dot B A B P * dot C B C P * dot A C A P ∧
      dot A B A P * dot B C B P * dot C A C P - ((e * cr A B A P) * (e * cr B C B P) * dot C A C P
      + (e * cr B C B P) * (e * cr C A C P) * dot A B A P + (e * cr C A C P) * (e * cr A B A P) * dot B C B P) = 0)) := by
    intro P hP
    have hN := N P hP
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hN.pos
    have m1 : P ≠ A := by rintro rfl; have := hP.1; simp [cr] at this
    have m2 : P ≠ B := by rintro rfl; have := hP.2.1; simp [cr] at this
    have m3 : P ≠ C := by rintro rfl; have := hP.2.2; simp [cr] at this
    unfold Cond
    rw [conc_iff tri ⟨k1, k2, k3, k4, k5, k6⟩, ang_iff he n1.1 n2.1 n1.2.symm m1 m2 m3 hN.Sa0 hN.Sb0 hN.Sc0 k1 k3 k5]
  have iI := hI.1
  have iO := inside_center tri hA hB hC hO₁ hO₂
  have iH := inside_ortho hA hB hC hH
  -- distances from the incenter to the sides
  have eD : ∀ P F' X Y, X ≠ Y → 0 < e * cr X Y X P → Foot F' P X Y → e * cr X Y X P = dist P F' * dist X Y := by
    intro P F' X Y h h1 h2
    rw [foot_dist h h2, div_mul_cancel₀ _ (dist_pos.2 h).ne']
    rcases he with rfl | rfl
    · rw [one_mul] at *; exact (abs_of_pos h1).symm
    · rw [neg_one_mul] at *; exact (abs_of_neg (by linarith)).symm
  have sb : dist C A ^ 2 = dot C A C B + dot A B A C := by rw [dist_sq]; simp only [dot]; ring
  have sa : dist B C ^ 2 = dot B A B C + dot C A C B := by rw [dist_sq]; simp only [dot]; ring
  have sc : dist A B ^ 2 = dot A B A C + dot B A B C := by rw [dist_sq]; simp only [dot]; ring
  have hNI := N I iI
  obtain ⟨-, f1, f2, f3, f4, f5⟩ := hI
  have g1 : e * cr B C B I = dist I D * dist B C := eD I D B C n2.1.symm hNI.Sa0 f1
  have g2 : e * cr C A C I = dist I D * dist C A := by rw [f4]; exact eD I E C A n1.2 hNI.Sb0 f2
  have g3 : e * cr A B A I = dist I D * dist A B := by rw [f4, f5]; exact eD I F A B n1.1.symm hNI.Sc0 f3
  have cI := (cond I iI).2 (hNI.of_I a0 b0 c0 sa sb sc g1 g2 g3)
  have v1 : ∀ P, dist P A = dist P B → dot A B A P = dot B A B P := by
    intro P h; rw [dist_eq_iff] at h; simp only [dot]; linear_combination h
  have v2 : ∀ P, dist P A = dist P C → dot C A C P = dot A C A P := by
    intro P h; rw [dist_eq_iff] at h; simp only [dot]; linear_combination -h
  have v3 : ∀ P, dist P B = dist P C → dot B C B P = dot C B C P := by
    intro P h; rw [dist_eq_iff] at h; simp only [dot]; linear_combination h
  have cO : Cond A B C O := by
    have h1 := v1 O hO₁
    have h2 := v2 O hO₂
    have h3 := v3 O (hO₁.symm.trans hO₂)
    refine (cond O iO).2 ⟨by rw [h1, h2, h3], (N O iO).of_same ?_ ?_⟩ <;> rw [h1, h2, h3]
  have w1 : dot A B A H = dot A B A C := by have := hH.2.2; simp only [Perp, dot] at *; linear_combination this
  have w2 : dot B A B H = dot B A B C := by have := hH.2.2; simp only [Perp, dot] at *; linear_combination -this
  have w3 : dot B C B H = dot B A B C := by have := hH.1; simp only [Perp, dot] at *; linear_combination this
  have w4 : dot C B C H = dot C A C B := by have := hH.1; simp only [Perp, dot] at *; linear_combination -this
  have w5 : dot C A C H = dot C A C B := by have := hH.2.1; simp only [Perp, dot] at *; linear_combination this
  have w6 : dot A C A H = dot A B A C := by have := hH.2.1; simp only [Perp, dot] at *; linear_combination -this
  have cH : Cond A B C H := by
    refine (cond H iH).2 ⟨by rw [w1, w2, w3, w4, w5, w6]; ring, (N H iH).of_H ?_ ?_ ?_⟩
    · have h := hH.2.2; simp only [Perp] at h
      linear_combination (norm := (simp only [dot, cr]; ring)) cr C A C H * cr A B A C * he2 + dot C A C A * h
    · have h := hH.1; simp only [Perp] at h
      linear_combination (norm := (simp only [dot, cr]; ring)) cr A B A H * cr A B A C * he2 + dot A B A B * h
    · have h := hH.2.1; simp only [Perp] at h
      linear_combination (norm := (simp only [dot, cr]; ring)) cr B C B H * cr A B A C * he2 + dot B C B C * h
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext P
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hP, hc⟩
      obtain ⟨c1, c2⟩ := (cond P hP).1 hc
      have hN := N P hP
      rcases hN.orders c2 c1 sc1 sc2 sc3 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left
        obtain ⟨b1, b2⟩ := hN.bis h1 h2
        have dd : ∀ X Y : Pt, X ≠ Y → 0 < dot X Y X Y := by
          intro X Y h; have := pow_pos (dist_pos.2 h) 2; rw [dist_sq] at this; simp only [dot]; linarith
        obtain ⟨D', d1⟩ := foot_ex P B C (dd _ _ n2.1.symm)
        obtain ⟨E', d2⟩ := foot_ex P C A (dd _ _ n1.2)
        obtain ⟨F', d3⟩ := foot_ex P A B (dd _ _ n1.1.symm)
        rw [← sb, ← sc, eD P E' C A n1.2 hN.Sb0 d2, eD P F' A B n1.1.symm hN.Sc0 d3] at b1
        rw [← sa, ← sc, eD P D' B C n2.1.symm hN.Sa0 d1, eD P F' A B n1.1.symm hN.Sc0 d3] at b2
        have q1 : dist P F' = dist P E' := by
          apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
          apply mul_right_cancel₀ (by positivity : dist C A ^ 2 * dist A B ^ 2 ≠ 0); linear_combination b1
        have q2 : dist P D' = dist P F' := by
          apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
          apply mul_right_cancel₀ (by positivity : dist B C ^ 2 * dist A B ^ 2 ≠ 0); linear_combination b2
        exact (inc_unique ⟨hP, d1, d2, d3, q2.trans q1, q1.symm⟩ ⟨iI, f1, f2, f3, f4, f5⟩).1
      · right; left
        refine center_unique tri hO₁ hO₂ ?_ ?_ <;> rw [dist_eq_iff] <;> simp only [dot] at h1 h3
        · linear_combination h1
        · linear_combination -h3
      · right; right
        have p1 : dot A B A B ≠ 0 := by have := pow_pos c0 2; rw [dist_sq] at this; simp only [dot]; intro h; linarith
        have p2 : dot B C B C ≠ 0 := by have := pow_pos a0 2; rw [dist_sq] at this; simp only [dot]; intro h; linarith
        have p3 : dot C A C A ≠ 0 := by have := pow_pos b0 2; rw [dist_sq] at this; simp only [dot]; intro h; linarith
        refine ortho_unique tri hH ⟨?_, ?_, ?_⟩
        · refine mul_left_cancel₀ p1 ?_
          linear_combination (norm := (simp only [dot, cr]; ring)) h2 - cr A B A P * cr A B A C * he2
        · refine mul_left_cancel₀ p2 ?_
          linear_combination (norm := (simp only [dot, cr]; ring)) h3 - cr B C B P * cr A B A C * he2
        · refine mul_left_cancel₀ p3 ?_
          linear_combination (norm := (simp only [dot, cr]; ring)) h1 - cr C A C P * cr A B A C * he2
    · rintro (rfl | rfl | rfl)
      exacts [⟨iI, cI⟩, ⟨iO, cO⟩, ⟨iH, cH⟩]
  · rintro rfl
    have h1 := v1 I hO₁
    have h3 := v3 I (hO₁.symm.trans hO₂)
    have k1 : dot A B A I + dot B A B I = dist A B ^ 2 := by rw [dist_sq]; simp only [dot]; ring
    have k2 : dot B C B I + dot C B C I = dist B C ^ 2 := by rw [dist_sq]; simp only [dot]; ring
    have m1 := hNI.n4
    have m2 := hNI.n3
    rw [← sc, g3, ← h1] at m1
    rw [← sa, g1] at m2
    rw [show dot A B A I = dist A B ^ 2 / 2 by linarith] at m1
    rw [show dot B C B I = dist B C ^ 2 / 2 by linarith] at m2
    apply s1
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    apply mul_left_cancel₀ (by positivity : (1 / 4 * dist A B ^ 2 * dist B C ^ 2) ≠ 0)
    linear_combination dist B C ^ 2 * m1 - dist A B ^ 2 * m2
  · rintro rfl
    have h1 := v1 O hO₁
    rw [w1, w2] at h1; exact sc1 h1
  · rintro rfl
    have m1 := hNI.n1
    have m2 := hNI.n2
    rw [← sc, g3, w1] at m1
    rw [← sb, g2, w6] at m2
    apply s3
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    have : dot A B A C ≠ 0 := hA.ne'
    apply mul_left_cancel₀ (pow_ne_zero 2 this)
    linear_combination dist C A ^ 2 * m1 - dist A B ^ 2 * m2

#print axioms tst2016_p6
