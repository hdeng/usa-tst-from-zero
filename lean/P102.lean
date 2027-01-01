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

/-- The points `P 0, P 1, …` are vertices of a convex polygon in this order (in either direction). For points on a circle this
says that they are different and lie on the circle in this order. -/
def CycOrder {n : ℕ} (P : Fin n → Pt) : Prop :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ i j k, i < j → j < k → 0 < e * cr (P i) (P j) (P i) (P k)

lemma chord_alg (a0 a1 b0 b1 p0 p1 x y : ℝ) (ha : a0^2+a1^2-1 = 0) (hb : b0^2+b1^2-1 = 0) (hp : p0^2+p1^2-1 = 0)
    (hx : x^2+y^2-1 = 0) :
    ((p0-x)*(b1-y)-(p1-y)*(b0-x)) * ((a0-x)^2+(a1-y)^2) * ((b0-a0)*(p1-a1)-(b1-a1)*(p0-a0))
      + ((p0-b0)^2+(p1-b1)^2) * ((a0-x)*(b1-y)-(a1-y)*(b0-x)) * ((p0-a0)*(y-a1)-(p1-a1)*(x-a0)) = 0 := by
  linear_combination (-a1*b0*b1*p0 + a0*b1^2*p0 + a1*b1*p0^2 - b1^2*p0^2 + a1*b0^2*p1 - a0*b0*b1*p1 + b0^2*b1*p1 + b1^3*p1 - a1*b0*p0*p1 - a0*b1*p0*p1 + b1*p0^2*p1 + a0*b0*p1^2 - b0^2*p1^2 - 2*b1^2*p1^2 + b1*p1^3 + a1*b0*b1*x - a0*b1^2*x - a1*b1*p0*x - b1^2*p0*x - a1*b0*p1*x + 2*a0*b1*p1*x + b0*b1*p1*x + a1*p0*p1*x + b1*p0*p1*x - a0*p1^2*x - b0*p1^2*x + 2*b1^2*x^2 - 4*b1*p1*x^2 + 2*p1^2*x^2 - a1*b0^2*y + a0*b0*b1*y - b0^2*b1*y - b1^3*y + 2*a1*b0*p0*y - a0*b1*p0*y + b0*b1*p0*y - a1*p0^2*y - a0*b0*p1*y + b1^2*p1*y + a0*p0*p1*y + b0*p0*p1*y - p0^2*p1*y + b1*p1^2*y - p1^3*y - 2*b0*b1*x*y + 2*b1*p0*x*y + 2*b0*p1*x*y - 2*p0*p1*x*y + b0^2*y^2 + b1^2*y^2 - 2*b0*p0*y^2 + p0^2*y^2 - 2*b1*p1*y^2 + p1^2*y^2)*ha + (a1^2*b0*p0 - a0*a1*b1*p0 - 2*a1^2*p0^2 - a0*a1*b0*p1 - a1^2*b1*p1 + 2*a0*a1*p0*p1 - a1^2*b0*x + a0*a1*b1*x + a1^2*p0*x + a1*b1*p0*x - a0*a1*p1*x + a1*b0*p1*x - 2*a0*b1*p1*x - 2*a1*p0*p1*x + 2*a0*p1^2*x + a1^2*x^2 - a1*b1*x^2 + b1*p1*x^2 - p1^2*x^2 + a0*a1*b0*y + a1^2*b1*y - a0*a1*p0*y - 2*a1*b0*p0*y + a0*b1*p0*y + 4*a1*p0^2*y - a1^2*p1*y + a0*b0*p1*y - 2*a0*p0*p1*y + 2*a1*p1^2*y + a1*b0*x*y + a0*b1*x*y - a1*p0*x*y - b1*p0*x*y - a0*p1*x*y - b0*p1*x*y + 2*p0*p1*x*y - a1*x^2*y + p1*x^2*y + a1^2*y^2 - a0*b0*y^2 + a0*p0*y^2 + b0*p0*y^2 - 2*p0^2*y^2 - a1*p1*y^2 - p1^2*y^2 - a1*y^3 + p1*y^3 + a1*p1 + b1*p1 - p1^2 - a1*y - b1*y + y^2)*hb + (2*a0*a1*b0*b1 + 2*a1^2*b1^2 + a1^2*b0*p0 - a0*a1*b1*p0 - a0*a1*b0*p1 - a1^2*b1*p1 + a1^2*b0*x - a0*a1*b1*x - 2*a1*b0*b1*x + 2*a0*b1^2*x - a1^2*p0*x + a1*b1*p0*x + a0*a1*p1*x + a1*b0*p1*x - 2*a0*b1*p1*x + a1^2*x^2 - b1^2*x^2 - a1*p1*x^2 + b1*p1*x^2 - a0*a1*b0*y - a1^2*b1*y - 2*a0*b0*b1*y - 2*a1*b1^2*y + a0*a1*p0*y - 2*a1*b0*p0*y + a0*b1*p0*y + a1^2*p1*y + a0*b0*p1*y - a1*b0*x*y - a0*b1*x*y + 2*b0*b1*x*y + a1*p0*x*y - b1*p0*x*y + a0*p1*x*y - b0*p1*x*y - a1*x^2*y + b1*x^2*y + a1^2*y^2 + a0*b0*y^2 - a1*b1*y^2 + b1^2*y^2 - a0*p0*y^2 + b0*p0*y^2 - a1*y^3 + b1*y^3 - 2*a1^2 + a1*b1 - b1^2 + b1*p1 + 3*a1*y - p1*y - y^2)*hp + (-2*a0*a1*b0*b1 - 2*a1^2*b1^2 - 2*a1^2*b0*p0 + 2*a0*a1*b1*p0 + a1*b0*b1*p0 - a0*b1^2*p0 + 2*a0*a1*b0*p1 + 2*a1^2*b1*p1 + a0*b0*b1*p1 + a1*b1^2*p1 - 2*a0*a1*p0*p1 + a1*b0*p0*p1 + a0*b1*p0*p1 - 2*a1^2*p1^2 - a0*b0*p1^2 + a1*b1*p1^2 + a1*b0*b1*x - a0*b1^2*x - a1*b1*p0*x + b1^2*p0*x - a1*b0*p1*x + 2*a0*b1*p1*x - b0*b1*p1*x + a1*p0*p1*x - b1*p0*p1*x - a0*p1^2*x + b0*p1^2*x + a0*b0*b1*y + a1*b1^2*y + 2*a1*b0*p0*y - a0*b1*p0*y - b0*b1*p0*y - a0*b0*p1*y - b1^2*p1*y + a0*p0*p1*y - b0*p0*p1*y + a1*p1^2*y - b1*p1^2*y + 2*a1^2 - a1*b1 + b1^2 - a1*p1 - 2*b1*p1 + p1^2 - 2*a1*y + b1*y + p1*y)*hx

/-- Seen from a point `P` of a circle, the order of the other points is transitive. -/
lemma trans_circ {P Q R S : Pt} {e : ℝ} (hP : P 0 ^ 2 + P 1 ^ 2 = 1) (hQ : Q 0 ^ 2 + Q 1 ^ 2 = 1) (hR : R 0 ^ 2 + R 1 ^ 2 = 1)
    (hS : S 0 ^ 2 + S 1 ^ 2 = 1) (h1 : 0 < e * cr P Q P R) (h2 : 0 < e * cr P R P S) : 0 < e * cr P Q P S := by
  have n : ∀ X : Pt, X 0 ^ 2 + X 1 ^ 2 = 1 → X ≠ P → 0 < 1 - (P 0 * X 0 + P 1 * X 1) := by
    intro X hX h
    have := pow_pos (dist_pos.2 h) 2
    rw [dist_sq] at this
    linarith
  have ne : ∀ X Y, 0 < e * cr P X P Y → X ≠ P ∧ Y ≠ P := fun X Y h => ne_of_cr (by intro h'; rw [h'] at h; simp at h)
  have a1 := n Q hQ (ne _ _ h1).1
  have a2 := n R hR (ne _ _ h1).2
  have a3 := n S hS (ne _ _ h2).2
  have : (1 - (P 0 * R 0 + P 1 * R 1)) * (e * cr P Q P S) =
      (1 - (P 0 * S 0 + P 1 * S 1)) * (e * cr P Q P R) + (1 - (P 0 * Q 0 + P 1 * Q 1)) * (e * cr P R P S) := by
    linear_combination (norm := (simp only [cr]; ring)) (-e) * (cr P Q P S - cr P Q P R - cr P R P S) * hP
  have h3 : 0 < (1 - (P 0 * R 0 + P 1 * R 1)) * (e * cr P Q P S) := by rw [this]; positivity
  exact pos_of_mul_pos_right h3 a2.le

/-- The second point on the unit circle of the line through `A` parallel to `UV`. -/
lemma par_pt (A U V : Pt) (hA : A 0 ^ 2 + A 1 ^ 2 = 1) (hU1 : U 0 ^ 2 + U 1 ^ 2 = 1)
    (hV1 : V 0 ^ 2 + V 1 ^ 2 = 1) (h : dist A V < dist A U) :
    ∃ (κ : ℝ) (E : Pt), 0 < κ ∧ E 0 ^ 2 + E 1 ^ 2 = 1 ∧ E 0 = A 0 + κ * (U 0 - V 0) ∧ E 1 = A 1 + κ * (U 1 - V 1) := by
  rw [dist_lt_iff] at h
  have hU : 0 < (U 0 - V 0) ^ 2 + (U 1 - V 1) ^ 2 := by
    rw [← dist_sq]; refine pow_pos (dist_pos.2 ?_) 2; rintro rfl; exact lt_irrefl _ h
  refine ⟨-2 * (A 0 * (U 0 - V 0) + A 1 * (U 1 - V 1)) / ((U 0 - V 0) ^ 2 + (U 1 - V 1) ^ 2),
    !₂[A 0 + -2 * (A 0 * (U 0 - V 0) + A 1 * (U 1 - V 1)) / ((U 0 - V 0) ^ 2 + (U 1 - V 1) ^ 2) * (U 0 - V 0),
      A 1 + -2 * (A 0 * (U 0 - V 0) + A 1 * (U 1 - V 1)) / ((U 0 - V 0) ^ 2 + (U 1 - V 1) ^ 2) * (U 1 - V 1)], ?_, ?_, by simp, by simp⟩
  · apply div_pos _ hU; linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp
    linear_combination ((U 0 - V 0) ^ 2 + (U 1 - V 1) ^ 2) ^ 2 * hA

set_option maxRecDepth 5000 in
lemma core (A V1 V2 B U2 U1 : Pt) (hA : A 0 ^ 2 + A 1 ^ 2 = 1) (hB : B 0 ^ 2 + B 1 ^ 2 = 1)
    (hV1 : V1 0 ^ 2 + V1 1 ^ 2 = 1) (hV2 : V2 0 ^ 2 + V2 1 ^ 2 = 1) (hU1 : U1 0 ^ 2 + U1 1 ^ 2 = 1)
    (hU2 : U2 0 ^ 2 + U2 1 ^ 2 = 1) (ho : CycOrder ![A, V1, V2, B, U2, U1])
    (h1 : dist B V2 < dist B U2) (h2 : dist A V1 < dist A U1) :
    ∃ (K : Pt) (c : ℝ), ∀ X : Pt, X 0 ^ 2 + X 1 ^ 2 = 1 → CycOrder ![A, V1, X, V2, B, U2, U1] →
      ∀ C D : Pt, OnLine C X A → OnLine C U1 V1 → OnLine D X B → OnLine D U2 V2 →
        cr X C X D ≠ 0 ∧ ∀ O : Pt, dist O X = dist O C → dist O X = dist O D → dist O K ^ 2 - dist O X ^ 2 = c := by
  obtain ⟨e, he, ho⟩ := ho
  obtain ⟨η, E, η0, hE, E0, E1⟩ := par_pt A U1 V1 hA hU1 hV1 h2
  obtain ⟨κ, F, κ0, hF, F0, F1⟩ := par_pt B U2 V2 hB hU2 hV2 h1
  have o023 : 0 < e * cr A V2 A B := ho 0 2 3 (by decide) (by decide)
  have o034 : 0 < e * cr A B A U2 := ho 0 3 4 (by decide) (by decide)
  have o015 : 0 < e * cr A V1 A U1 := ho 0 1 5 (by decide) (by decide)
  have o045 : 0 < e * cr A U2 A U1 := ho 0 4 5 (by decide) (by decide)
  have o234 : 0 < e * cr V2 B V2 U2 := ho 2 3 4 (by decide) (by decide)
  have f1 : 0 < e * cr A B A F := by
    have : e * cr A B A F = κ * (e * cr A B A U2 + e * cr A V2 A B) := by simp only [cr, F0, F1]; ring
    rw [this]; positivity
  have f2 : 0 < e * cr A U1 A E := by
    have : e * cr A U1 A E = η * (e * cr A V1 A U1) := by simp only [cr, E0, E1]; ring
    rw [this]; positivity
  have f3 : 0 < e * cr U2 B U2 F := by
    have : e * cr U2 B U2 F = κ * (e * cr V2 B V2 U2) := by simp only [cr, F0, F1]; ring
    rw [this]; positivity
  have f4 : 0 < e * cr A F A U2 := by
    have := trans_circ hU2 hA hB hF (by rwa [(cr_perm ..).2.1]) f3
    rwa [(cr_perm ..).2.1] at this
  have f5 := trans_circ hA hF hU1 hE (trans_circ hA hF hU2 hU1 f4 o045) f2
  have f6 := trans_circ hA hB hF hE f1 f5
  have nz : ∀ x : ℝ, 0 < e * x → x ≠ 0 := by rintro x h rfl; simp at h
  have nz' : ∀ {e x : ℝ}, 0 < e * x → x ≠ 0 := by rintro e x h rfl; simp at h
  have G1 := nz _ f6
  have G2 := nz _ f1
  have N0 : cr A F B E ≠ 0 := by
    apply nz; have : e * cr A F B E = e * cr A F A E + e * cr A B A F := by simp only [cr]; ring
    rw [this]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = cr A B B E / cr A F B E := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = cr A B A F / cr A F B E := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Pt, K = !₂[A 0 + m * (F 0 - A 0), A 1 + m * (F 1 - A 1)] := ⟨_, rfl⟩
  have K0 : K 0 = A 0 + m * (F 0 - A 0) := by rw [hK]; simp
  have K1 : K 1 = A 1 + m * (F 1 - A 1) := by rw [hK]; simp
  have L0 : K 0 = B 0 + k * (E 0 - B 0) := by
    rw [K0, hm, hk]; field_simp; simp only [cr]; ring
  have L1 : K 1 = B 1 + k * (E 1 - B 1) := by
    rw [K1, hm, hk]; field_simp; simp only [cr]; ring
  have G2 : cr B A B F ≠ 0 := by rw [(cr_perm ..).2.2]; exact neg_ne_zero.2 G2
  obtain ⟨j1, hj1⟩ : ∃ j, j * cr A B A E = ((E 0 - B 0) ^ 2 + (E 1 - B 1) ^ 2) * cr A E A U1 :=
    ⟨((E 0 - B 0) ^ 2 + (E 1 - B 1) ^ 2) * cr A E A U1 / cr A B A E, by field_simp⟩
  obtain ⟨j2, hj2⟩ : ∃ j, j * cr B A B F = ((F 0 - A 0) ^ 2 + (F 1 - A 1) ^ 2) * cr B F B U2 :=
    ⟨((F 0 - A 0) ^ 2 + (F 1 - A 1) ^ 2) * cr B F B U2 / cr B A B F, by field_simp⟩
  refine ⟨K, K 0 ^ 2 + K 1 ^ 2 - 1 - k * j1 - m * j2, ?_⟩
  intro X hX ⟨e', he', hx⟩ C D c1 c2 d1 d2
  have x1 : cr A X A B ≠ 0 := nz' (hx 0 2 4 (by decide) (by decide))
  have x2 : cr V1 X V1 U1 ≠ 0 := nz' (hx 1 2 6 (by decide) (by decide))
  have x3 : cr X V2 X U2 ≠ 0 := nz' (hx 2 3 5 (by decide) (by decide))
  have Δ0 : cr X A X B ≠ 0 := by rw [(cr_perm ..).2.2]; exact neg_ne_zero.2 x1
  have par : ∀ C A : Pt, X ≠ A → OnLine C X A → ∃ t, C 0 = X 0 + t * (A 0 - X 0) ∧ C 1 = X 1 + t * (A 1 - X 1) := by
    intro C A hne h
    have hn : 0 < (X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 := by rw [← dist_sq]; have := dist_pos.2 hne; positivity
    simp only [OnLine, cr] at h
    refine ⟨((A 0 - X 0) * (C 0 - X 0) + (A 1 - X 1) * (C 1 - X 1)) / ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2), ?_, ?_⟩
    · field_simp; linear_combination (-(A 1 - X 1)) * h
    · field_simp; linear_combination (A 0 - X 0) * h
  obtain ⟨u, u0, u1⟩ := par C A (ne_of_cr Δ0).1.symm c1
  obtain ⟨w, w0, w1⟩ := par D B (ne_of_cr Δ0).2.symm d1
  have hu : u ≠ 0 := by
    rintro rfl
    apply x2
    have : cr V1 X V1 U1 = cr U1 V1 U1 C := by simp only [cr, u0, u1]; ring
    rw [this]; exact c2
  have hw : w ≠ 0 := by
    rintro rfl
    apply x3
    have : cr X V2 X U2 = -cr U2 V2 U2 D := by simp only [cr, w0, w1]; ring
    rw [this, d2, neg_zero]
  constructor
  · have : cr X C X D = u * w * cr X A X B := by simp only [cr, u0, u1, w0, w1]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero hu hw) Δ0
  intro O o1 o2
  have c3 : (1 - u) * cr A E A X = cr A E A U1 := by
    have : (1 - u) * cr A E A X - cr A E A U1 = η * cr U1 V1 U1 C * (-1) := by simp only [cr, u0, u1, E0, E1]; ring
    rw [c2] at this; linarith
  have d3 : (1 - w) * cr B F B X = cr B F B U2 := by
    have : (1 - w) * cr B F B X - cr B F B U2 = κ * cr U2 V2 U2 D * (-1) := by simp only [cr, w0, w1, F0, F1]; ring
    rw [d2] at this; linarith
  have a1 : cr X K X B * (1 - u) * ((A 0 - X 0) ^ 2 + (A 1 - X 1) ^ 2) = -(cr X A X B * (k * j1)) := by
    apply mul_right_cancel₀ G1
    have := chord_alg (A 0) (A 1) (B 0) (B 1) (E 0) (E 1) (X 0) (X 1) (by linarith) (by linarith) (by linarith) (by linarith)
    have hKB : cr X K X B = k * cr X E X B := by simp only [cr, L0, L1]; ring
    rw [hKB]
    linear_combination (norm := (simp only [cr]; ring)) k * (1 - u) * this + k * cr X A X B * hj1
      - k * cr X A X B * ((E 0 - B 0) ^ 2 + (E 1 - B 1) ^ 2) * c3
  have b1 : cr X A X K * (1 - w) * ((B 0 - X 0) ^ 2 + (B 1 - X 1) ^ 2) = -(cr X A X B * (m * j2)) := by
    apply mul_right_cancel₀ G2
    have := chord_alg (B 0) (B 1) (A 0) (A 1) (F 0) (F 1) (X 0) (X 1) (by linarith) (by linarith) (by linarith) (by linarith)
    have hKB : cr X A X K = m * cr X A X F := by simp only [cr, K0, K1]; ring
    rw [hKB]
    linear_combination (norm := (simp only [cr]; ring)) (-m) * (1 - w) * this + m * cr X A X B * hj2
      - m * cr X A X B * ((F 0 - A 0) ^ 2 + (F 1 - A 1) ^ 2) * d3
  rw [dist_eq_iff] at o1 o2
  have o3 : 2 * ((O 0 - X 0) * (A 0 - X 0) + (O 1 - X 1) * (A 1 - X 1)) = u * ((A 0 - X 0) ^ 2 + (A 1 - X 1) ^ 2) := by
    rw [u0, u1] at o1; apply mul_left_cancel₀ hu; linear_combination o1
  have o4 : 2 * ((O 0 - X 0) * (B 0 - X 0) + (O 1 - X 1) * (B 1 - X 1)) = w * ((B 0 - X 0) ^ 2 + (B 1 - X 1) ^ 2) := by
    rw [w0, w1] at o2; apply mul_left_cancel₀ hw; linear_combination o2
  rw [dist_sq, dist_sq]
  apply mul_left_cancel₀ Δ0
  linear_combination (norm := (simp only [cr]; ring)) a1 + b1 - cr X K X B * o3 - cr X A X K * o4 + cr X K X B * (hX - hA) + cr X A X K * (hX - hB) - cr X A X B * hX

/-- USA TST 2021 Problem 2.
`A, V₁, V₂, B, U₂, U₁` are fixed points on the circle with center `Z` and radius `R`, in this order (`CycOrder`), with
`BU₂ > AU₁ > BV₂ > AV₁`. The point `X` moves on the circle inside the arc `V₁V₂` that does not contain `A` or `B`: the points
`A, V₁, X, V₂, B, U₂, U₁` are in this order. `XA` meets line `U₁V₁` at `C`, and `XB` meets line `U₂V₂` at `D`. There are a fixed
point `K` and a real number `c` such that for every such `X`, `C`, `D`: the points `X, C, D` form a triangle, and if `O` is its
circumcenter and `ρ` its circumradius (`OX = OC = OD = ρ`), then `OK² - ρ² = c`. -/
theorem tst2021_p2 (Z A V₁ V₂ B U₂ U₁ : Pt) (R : ℝ)
    (hA : dist A Z = R) (hV₁ : dist V₁ Z = R) (hV₂ : dist V₂ Z = R) (hB : dist B Z = R) (hU₂ : dist U₂ Z = R)
    (hU₁ : dist U₁ Z = R) (ho : CycOrder ![A, V₁, V₂, B, U₂, U₁])
    (h₁ : dist A U₁ < dist B U₂) (h₂ : dist B V₂ < dist A U₁) (h₃ : dist A V₁ < dist B V₂) :
    ∃ (K : Pt) (c : ℝ), ∀ X : Pt, dist X Z = R → CycOrder ![A, V₁, X, V₂, B, U₂, U₁] →
      ∀ C D : Pt, OnLine C X A → OnLine C U₁ V₁ → OnLine D X B → OnLine D U₂ V₂ →
        ¬Collinear ℝ ({X, C, D} : Set Pt) ∧
          ∀ (O : Pt) (ρ : ℝ), dist O X = ρ → dist O C = ρ → dist O D = ρ → dist O K ^ 2 - ρ ^ 2 = c := by
  have hZ : Z ≠ A := by
    rintro rfl
    rw [dist_self] at hA
    rw [← hA] at hV₁ hV₂ hB hU₂ hU₁
    rw [dist_eq_zero.1 hU₁, dist_eq_zero.1 hV₁] at *
    rw [dist_eq_zero.1 hB, dist_eq_zero.1 hV₂] at *
    exact lt_irrefl _ h₂
  obtain ⟨T, k, hT, eZ, eA⟩ := frame Z A hZ
  have ds : ∀ P Q, dist (T P) (T Q) ^ 2 = k * dist P Q ^ 2 := by
    intro P Q
    have := hT.dot P Q P Q
    rw [dist_sq, dist_sq]; simp only [dot] at this; linarith
  have un : ∀ P, dist P Z = R → T P 0 ^ 2 + T P 1 ^ 2 = 1 := by
    intro P h
    have h2 := (hT.dist P Z A Z).2 (h.trans hA.symm)
    rw [eZ, eA, dist_eq_iff] at h2
    simpa using h2
  have cy6 : ∀ P₀ P₁ P₂ P₃ P₄ P₅, CycOrder ![P₀, P₁, P₂, P₃, P₄, P₅] → CycOrder ![T P₀, T P₁, T P₂, T P₃, T P₄, T P₅] := by
    rintro P₀ P₁ P₂ P₃ P₄ P₅ ⟨e, he, h⟩
    refine ⟨e, he, fun i j l hij hjl => ?_⟩
    have := mul_pos hT.pos (h i j l hij hjl)
    have e6 : ∀ i, (![T P₀, T P₁, T P₂, T P₃, T P₄, T P₅] : Fin 6 → Pt) i = T ((![P₀, P₁, P₂, P₃, P₄, P₅] : Fin 6 → Pt) i) := by
      intro i; fin_cases i <;> rfl
    rw [e6, e6, e6, hT.cr]; linarith
  have cy7 : ∀ P₀ P₁ P₂ P₃ P₄ P₅ P₆, CycOrder ![P₀, P₁, P₂, P₃, P₄, P₅, P₆] →
      CycOrder ![T P₀, T P₁, T P₂, T P₃, T P₄, T P₅, T P₆] := by
    rintro P₀ P₁ P₂ P₃ P₄ P₅ P₆ ⟨e, he, h⟩
    refine ⟨e, he, fun i j l hij hjl => ?_⟩
    have := mul_pos hT.pos (h i j l hij hjl)
    have e6 : ∀ i, (![T P₀, T P₁, T P₂, T P₃, T P₄, T P₅, T P₆] : Fin 7 → Pt) i =
        T ((![P₀, P₁, P₂, P₃, P₄, P₅, P₆] : Fin 7 → Pt) i) := by
      intro i; fin_cases i <;> rfl
    rw [e6, e6, e6, hT.cr]; linarith
  obtain ⟨K', c, hK⟩ := core (T A) (T V₁) (T V₂) (T B) (T U₂) (T U₁) (un _ hA) (un _ hB) (un _ hV₁) (un _ hV₂) (un _ hU₁) (un _ hU₂)
    (cy6 _ _ _ _ _ _ ho) ((hT.dist_lt ..).2 (h₂.trans h₁)) ((hT.dist_lt ..).2 (h₃.trans h₂))
  obtain ⟨K, rfl⟩ := hT.sur K'
  refine ⟨K, c / k, ?_⟩
  intro X hX hx C D c1 c2 d1 d2
  obtain ⟨n, h⟩ := hK (T X) (un _ hX) (cy7 _ _ _ _ _ _ _ hx) (T C) (T D) ((hT.onLine ..).2 c1) ((hT.onLine ..).2 c2)
    ((hT.onLine ..).2 d1) ((hT.onLine ..).2 d2)
  refine ⟨not_col ((hT.cr_ne ..).1 n), ?_⟩
  intro O ρ o1 o2 o3
  have := h (T O) ((hT.dist ..).2 (o1.trans o2.symm)) ((hT.dist ..).2 (o1.trans o3.symm))
  rw [ds, ds, o1] at this
  rw [eq_div_iff hT.pos.ne', ← this]; ring

set_option maxHeartbeats 2000000 in
/-- The hypotheses of the theorem can be satisfied: an example on the unit circle, with a point `X`. -/
example : ∃ (A V₁ X V₂ B U₂ U₁ : Pt), (∀ P ∈ [A, V₁, X, V₂, B, U₂, U₁], dist P !₂[(0 : ℝ), 0] = 1) ∧
    CycOrder ![A, V₁, V₂, B, U₂, U₁] ∧ CycOrder ![A, V₁, X, V₂, B, U₂, U₁] ∧
    dist A U₁ < dist B U₂ ∧ dist B V₂ < dist A U₁ ∧ dist A V₁ < dist B V₂ := by
  refine ⟨!₂[1, 0], !₂[3/5, 4/5], !₂[9/41, 40/41], !₂[-5/13, 12/13], !₂[-99/101, 20/101], !₂[-7/25, -24/25], !₂[9/41, -40/41],
    ?_, ⟨1, .inl rfl, ?_⟩, ⟨1, .inl rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [EuclideanSpace.dist_eq]; norm_num [Fin.sum_univ_two])
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (fin_cases k <;> first
          | exact absurd hjk (by decide)
          | (simp [cr]; norm_num; done)
          | (simp [cr]; done))
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (fin_cases k <;> first
          | exact absurd hjk (by decide)
          | (simp [cr]; norm_num; done)
          | (simp [cr]; done))
  all_goals rw [dist_lt_iff]; norm_num

#print axioms tst2021_p2
