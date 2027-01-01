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

open ComplexConjugate in
/-- For `v` seen from `0`: the square of the direction of `v → u` relative to the direction of `v → 0`. -/
noncomputable def sg (u v : ℂ) : ℂ := conj v * (u - v) / (v * conj (u - v))

section
open ComplexConjugate

lemma nd_ne {u v : ℂ} (h : conj u * v ≠ u * conj v) : u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h
  · simp
  · simp
  · ring

lemma cj {z : ℂ} (h : z ≠ 0) : conj z ≠ 0 := by simpa using h

/-- The center `c` of the circle `0uv`. -/
lemma step {c u v : ℂ} (h : conj u * v ≠ u * conj v) (h1 : c * conj u + conj c * u = u * conj u)
    (h2 : c * conj v + conj c * v = v * conj v) : c * (1 - sg u v) = u := by
  obtain ⟨-, v0, uv⟩ := nd_ne h
  have n := cj (sub_ne_zero.2 uv)
  rw [sg]; field_simp; rw [map_sub]; linear_combination v * h1 - u * h2

lemma slide {c c' d s : ℂ} (c0 : c ≠ 0) (d0 : d ≠ 0) (n : c' ≠ c) (h : c * conj d + conj c * d = d * conj d)
    (h' : c' * conj d + conj c' * d = d * conj d) (hs : c * (1 - s) = d) : sg c' c = s := by
  have n' := cj (sub_ne_zero.2 n)
  rw [sg, div_eq_iff (mul_ne_zero c0 n')]
  apply mul_left_cancel₀ d0
  rw [map_sub]
  linear_combination (c' - c) * h - (c - d) * (h' - h) + (c - d - s * c) * d * (conj c' - conj c) * 0 + d * (conj c' - conj c) * hs

lemma refl_symm {u v : ℂ} (u0 : u ≠ 0) (v0 : v ≠ 0) (n : u ≠ v) : v * (1 - sg u v) = u * (1 - sg v u) := by
  have n1 := cj (sub_ne_zero.2 n)
  have n2 := cj (sub_ne_zero.2 n.symm)
  rw [sg, sg]; field_simp; simp only [map_sub]; ring

variable {n : ℕ} {a : ZMod n → ℂ} {d : ℕ → ZMod n → ℂ} {N : ℕ}

/-- The rounds, written with the sides before the corners. -/
lemma gameS (d0 : d 0 = a) (nd : ∀ j < N, ∀ i, conj (d j i) * d j (i + 1) ≠ d j i * conj (d j (i + 1)))
    (hc : ∀ j < N, ∀ i, d (j + 1) i * conj (d j i) + conj (d (j + 1) i) * d j i = d j i * conj (d j i) ∧
      d (j + 1) i * conj (d j (i + 1)) + conj (d (j + 1) i) * d j (i + 1) = d j (i + 1) * conj (d j (i + 1))) :
    ∀ j ≤ N, ∀ i, (j < N → sg (d j (i - 1)) (d j i) = sg (a (i + j - 1)) (a (i + j))) ∧
      d j i * ∏ k ∈ Finset.range j, (1 - sg (a (i + 1 + k - 1)) (a (i + 1 + k))) = a i := by
  intro j
  induction j with
  | zero => intro _ i; simp [d0]
  | succ j ih =>
    intro hj i
    have hj' : j < N := hj
    have st : ∀ i, d (j + 1) i * (1 - sg (a (i + 1 + j - 1)) (a (i + 1 + j))) = d j i := by
      intro i
      have := step (nd j hj' i) (hc j hj' i).1 (hc j hj' i).2
      have h2 := (ih hj'.le (i + 1)).1 hj'
      rw [add_sub_cancel_right] at h2
      rwa [h2] at this
    constructor
    · intro hj2
      have h3 := nd (j + 1) hj2 (i - 1)
      rw [sub_add_cancel] at h3
      obtain ⟨h4, h5, h6⟩ := nd_ne h3
      have h7 := (hc j hj' (i - 1)).2
      rw [sub_add_cancel] at h7
      rw [slide h5 (nd_ne (nd j hj' i)).1 h6 (hc j hj' i).1 h7 (st i)]
      push_cast; congr 2 <;> ring
    · rw [Finset.prod_range_succ, mul_comm (∏ k ∈ _, _), ← mul_assoc, st]
      exact (ih hj'.le i).2

/-- The rounds, written with the sides after the corners. -/
lemma gameT (d0 : d 0 = a) (nd : ∀ j < N, ∀ i, conj (d j i) * d j (i + 1) ≠ d j i * conj (d j (i + 1)))
    (hc : ∀ j < N, ∀ i, d (j + 1) i * conj (d j i) + conj (d (j + 1) i) * d j i = d j i * conj (d j i) ∧
      d (j + 1) i * conj (d j (i + 1)) + conj (d (j + 1) i) * d j (i + 1) = d j (i + 1) * conj (d j (i + 1))) :
    ∀ j ≤ N, ∀ i, (j < N → sg (d j (i + 1)) (d j i) = sg (a (i + 1)) (a i)) ∧
      d j i * ∏ k ∈ Finset.range j, (1 - sg (a (i + k + 1)) (a (i + k))) = a (i + j) := by
  intro j
  induction j with
  | zero => intro _ i; simp [d0]
  | succ j ih =>
    intro hj i
    have hj' : j < N := hj
    have st : ∀ i, d (j + 1) i * (1 - sg (a (i + 1)) (a i)) = d j (i + 1) := by
      intro i
      have h0 : conj (d j (i + 1)) * d j i ≠ d j (i + 1) * conj (d j i) := by
        intro h; apply nd j hj' i; linear_combination -h
      have := step h0 (hc j hj' i).2 (hc j hj' i).1
      rwa [(ih hj'.le i).1 hj'] at this
    constructor
    · intro hj2
      obtain ⟨h4, h5, h6⟩ := nd_ne (nd (j + 1) hj2 i)
      exact slide h4 (nd_ne (nd j hj' i)).2.1 h6.symm (hc j hj' i).2 (hc j hj' (i + 1)).1 (st i)
    · rw [Finset.prod_range_succ', mul_comm (∏ k ∈ _, _), ← mul_assoc]
      have := (ih hj'.le (i + 1)).2
      simp only [Nat.cast_zero, add_zero]
      rw [st]
      convert this using 2
      · apply Finset.prod_congr rfl; intro k _; push_cast; congr 3 <;> ring
      · push_cast; ring_nf

lemma prod_all [NeZero n] (f : ZMod n → ℂ) (i : ZMod n) : ∏ k ∈ Finset.range n, f (i + k) = ∏ x, f x := by
  refine Finset.prod_bij (fun (k : ℕ) _ => i + (k : ZMod n)) ?_ ?_ ?_ ?_
  · intros; simp
  · intro k hk l hl h
    have h1 : (k : ZMod n) = l := add_left_cancel h
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hk), Nat.mod_eq_of_lt (Finset.mem_range.1 hl)] at h1
  · intro x _
    exact ⟨(x - i).val, Finset.mem_range.2 (ZMod.val_lt _), by simp⟩
  · intros; rfl

lemma const_of {α : Type*} [NeZero n] (f : ZMod n → α) (h : ∀ i, f (i + 1) = f i) (i k : ZMod n) : f i = f k := by
  have : ∀ m : ℕ, f (i + m) = f i := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← add_assoc, h, ih]
  have h2 := this (k - i).val
  rw [← h2]; congr 1; simp

/-- Round 0: the mirror images `a i (1 - s i)` of `0` in the sides are on a circle around `q`. -/
lemma ring0 {u v w q : ℂ} (v0 : v ≠ 0) (x0 : u ≠ v) (y0 : w ≠ v)
    (H : v * (v - q) * conj (u - v) * conj (w - v) = conj v * conj (v - q) * (u - v) * (w - v)) :
    ‖v * (1 - sg u v) - q‖ = ‖v * (1 - sg w v) - q‖ := by
  have n1 := sub_ne_zero.2 x0
  have n2 := sub_ne_zero.2 y0
  have n3 := cj n1
  have n4 := cj n2
  have n5 := cj v0
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.mul_conj, sg, sg]
  simp only [map_sub, map_mul, map_div₀, map_one, Complex.conj_conj] at *
  generalize conj v = V at *
  generalize conj q = Q at *
  generalize conj u = U at *
  generalize conj w = W at *
  generalize hx : u - v = x at *
  generalize hy : w - v = y at *
  generalize hX : U - V = X at *
  generalize hY : W - V = Y at *
  field_simp
  linear_combination (x * Y - y * X) * H

lemma assemble [NeZero n] (q : ℂ) (d' : ℕ → ZMod n → ℂ) (hN : N + 1 = n) (a0 : ∀ i, a i ≠ 0) (b0 : ∀ i, a i - q ≠ 0)
    (H : ∀ i, a i * (a i - q) * conj (a (i - 1) - a i) * conj (a (i + 1) - a i) =
      conj (a i) * conj (a i - q) * (a (i - 1) - a i) * (a (i + 1) - a i))
    (hxy : ∀ i, conj (a (i - 1) - a i) * (a (i + 1) - a i) ≠ (a (i - 1) - a i) * conj (a (i + 1) - a i))
    (d0 : d 0 = a) (nd : ∀ j < N, ∀ i, conj (d j i) * d j (i + 1) ≠ d j i * conj (d j (i + 1)))
    (hc : ∀ j < N, ∀ i, d (j + 1) i * conj (d j i) + conj (d (j + 1) i) * d j i = d j i * conj (d j i) ∧
      d (j + 1) i * conj (d j (i + 1)) + conj (d (j + 1) i) * d j (i + 1) = d j (i + 1) * conj (d j (i + 1)))
    (e0 : d' 0 = fun i => a i - q) (nd' : ∀ j < N, ∀ i, conj (d' j i) * d' j (i + 1) ≠ d' j i * conj (d' j (i + 1)))
    (hc' : ∀ j < N, ∀ i, d' (j + 1) i * conj (d' j i) + conj (d' (j + 1) i) * d' j i = d' j i * conj (d' j i) ∧
      d' (j + 1) i * conj (d' j (i + 1)) + conj (d' (j + 1) i) * d' j (i + 1) = d' j (i + 1) * conj (d' j (i + 1))) :
    ∃ m : ℂ, (∀ i k, ‖d N i - m * q‖ = ‖d N k - m * q‖) ∧ (∀ i, d N i ≠ d N (i + 1)) ∧
      (∀ i k, ‖d' N i + conj m * q‖ = ‖d' N k + conj m * q‖) ∧ (∀ i, d' N i ≠ d' N (i + 1)) := by
  have hn : ((N : ℕ) : ZMod n) = -1 := by
    have : ((N + 1 : ℕ) : ZMod n) = 0 := by rw [hN]; exact ZMod.natCast_self n
    push_cast at this; linear_combination this
  have pr : ∀ (f : ZMod n → ℂ) i, (∏ k ∈ Finset.range N, f (i + k)) * f (i - 1) = ∏ x, f x := by
    intro f i
    rw [← prod_all f i, show Finset.range n = Finset.range (N + 1) by rw [hN], Finset.prod_range_succ, hn, sub_eq_add_neg]
  have ab : ∀ i, a (i + 1) ≠ a i := by
    intro i h; apply hxy i; rw [h]; simp
  have ab' : ∀ i, a (i - 1) ≠ a i := by
    intro i h; apply hxy i; rw [h]; simp
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ x, (1 - sg (a (x - 1)) (a x)) := ⟨_, rfl⟩
  have k1 : ∀ i, d N i * M = a i * (1 - sg (a (i - 1)) (a i)) := by
    intro i
    have h1 := (gameS d0 nd hc N le_rfl i).2
    have h2 := pr (fun x => 1 - sg (a (x - 1)) (a x)) (i + 1)
    rw [add_sub_cancel_right] at h2
    rw [hM, ← h2, ← mul_assoc, h1]
  have rs : ∀ i, a (i - 1) * (1 - sg (a i) (a (i - 1))) = a i * (1 - sg (a (i - 1)) (a i)) := fun i =>
    (refl_symm (a0 _) (a0 _) (ab' i)).symm
  have ts : ∀ i, sg (a (i + 1) - q) (a i - q) = conj (sg (a (i - 1)) (a i)) := by
    intro i
    have h1 := cj (sub_ne_zero.2 (ab i))
    have h2 := cj (a0 i)
    have h3 := sub_ne_zero.2 (ab' i)
    have h4 := b0 i
    rw [sg, sg, map_div₀, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, sub_sub_sub_cancel_right]
    rw [div_eq_div_iff (mul_ne_zero h4 h1) (mul_ne_zero h2 h3)]
    linear_combination -H i
  have k2 : ∀ i, d' N i * conj M = (a i - q) * (1 - sg (a (i - 1) - q) (a i - q)) := by
    intro i
    have h1 := (gameT e0 nd' hc' N le_rfl i).2
    have h2 : conj M = ∏ x, (1 - sg (a (x + 1) - q) (a x - q)) := by
      rw [hM, map_prod]; apply Finset.prod_congr rfl; intro x _; rw [map_sub, map_one, ts]
    have h3 := pr (fun x => 1 - sg (a (x + 1) - q) (a x - q)) i
    rw [sub_add_cancel] at h3
    rw [h2, ← h3, ← mul_assoc, h1, hn, ← sub_eq_add_neg]
    exact (refl_symm (b0 _) (b0 _) (fun h => ab' i (by linear_combination h))).symm
  have g1 : ∀ i, a i * (1 - sg (a (i - 1)) (a i)) ≠ a (i + 1) * (1 - sg (a i) (a (i + 1))) := by
    intro i h
    have := rs (i + 1)
    rw [add_sub_cancel_right] at this
    rw [← this] at h
    have h2 := mul_left_cancel₀ (a0 i) h
    have h3 : sg (a (i - 1)) (a i) = sg (a (i + 1)) (a i) := by linear_combination -h2
    have h4 := cj (sub_ne_zero.2 (ab i))
    have h5 := cj (sub_ne_zero.2 (ab' i))
    rw [sg, sg, div_eq_div_iff (mul_ne_zero (a0 i) h5) (mul_ne_zero (a0 i) h4)] at h3
    apply hxy i
    apply mul_left_cancel₀ (mul_ne_zero (a0 i) (cj (a0 i))); linear_combination -h3
  have g2 : ∀ i, (a i - q) * (1 - sg (a (i - 1) - q) (a i - q)) ≠ (a (i + 1) - q) * (1 - sg (a i - q) (a (i + 1) - q)) := by
    intro i h
    have := refl_symm (b0 (i + 1)) (b0 i) (fun h => ab i (by linear_combination h))
    rw [← this] at h
    have h2 := mul_left_cancel₀ (b0 i) h
    have h3 : sg (a (i - 1) - q) (a i - q) = sg (a (i + 1) - q) (a i - q) := by linear_combination -h2
    have h4 := cj (sub_ne_zero.2 (ab i))
    have h5 := cj (sub_ne_zero.2 (ab' i))
    rw [sg, sg, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, div_eq_div_iff (mul_ne_zero (b0 i) h5) (mul_ne_zero (b0 i) h4)] at h3
    apply hxy i
    apply mul_left_cancel₀ (mul_ne_zero (b0 i) (cj (b0 i))); linear_combination -h3
  have M0 : M ≠ 0 := by
    intro h; apply g1 0; rw [← k1, h, mul_zero]
    have := k1 (0 + 1); rw [h, mul_zero, add_sub_cancel_right] at this; exact this
  have c1 : ∀ i k, ‖a i * (1 - sg (a (i - 1)) (a i)) - q‖ = ‖a k * (1 - sg (a (k - 1)) (a k)) - q‖ := by
    apply const_of (fun i => ‖a i * (1 - sg (a (i - 1)) (a i)) - q‖)
    intro i
    have h1 := rs (i + 1)
    simp only [add_sub_cancel_right] at h1 ⊢
    rw [← h1]
    exact (ring0 (a0 i) (ab' i) (ab i) (H i)).symm
  have c2 : ∀ i k, ‖(a i - q) * (1 - sg (a (i - 1) - q) (a i - q)) + q‖ = ‖(a k - q) * (1 - sg (a (k - 1) - q) (a k - q)) + q‖ := by
    apply const_of (fun i => ‖(a i - q) * (1 - sg (a (i - 1) - q) (a i - q)) + q‖)
    intro i
    simp only [add_sub_cancel_right]
    rw [← refl_symm (b0 (i + 1)) (b0 i) (fun h => ab i (by linear_combination h))]
    have := ring0 (u := a (i - 1) - q) (v := a i - q) (w := a (i + 1) - q) (q := -q) (b0 i)
      (fun h => ab' i (by linear_combination h)) (fun h => ab i (by linear_combination h))
      (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_neg_eq_add, sub_add_cancel]; linear_combination H i)
    rw [sub_neg_eq_add, sub_neg_eq_add] at this; exact this.symm
  have M0' := cj M0
  refine ⟨M⁻¹, ?_, ?_, ?_, ?_⟩
  · intro i k
    have h : ∀ i, d N i - M⁻¹ * q = (a i * (1 - sg (a (i - 1)) (a i)) - q) * M⁻¹ := by
      intro i; rw [← k1]; field_simp
    rw [h, h, norm_mul, norm_mul, c1 i k]
  · intro i h; apply g1 i; have := k1 (i + 1); rw [add_sub_cancel_right] at this; rw [← k1, h, this]
  · intro i k
    have h : ∀ i, d' N i + conj M⁻¹ * q = ((a i - q) * (1 - sg (a (i - 1) - q) (a i - q)) + q) * conj M⁻¹ := by
      intro i; rw [← k2, map_inv₀]; field_simp
    rw [h, h, norm_mul, norm_mul, c2 i k]
  · intro i h; apply g2 i; have := k2 (i + 1); rw [add_sub_cancel_right] at this; rw [← k2, h, this]

end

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

/-- Two different points cannot both be at constant distance from all corners of a closed path with an odd number of
steps and no zero step. -/
lemma center_uniq {n : ℕ} [NeZero n] (hn : Odd n) (z : ZMod n → Pt) (hz : ∀ i, z i ≠ z (i + 1)) (o o' : Pt)
    (h : ∀ i k, dist o (z i) = dist o (z k)) (h' : ∀ i k, dist o' (z i) = dist o' (z k)) : o = o' := by
  by_contra hne
  have h2 : ∀ i, z (i + 2) = z i := by
    intro i
    have e : i + 2 = i + 1 + 1 := by ring
    rw [e]
    exact circles_unique hne (hz (i + 1)).symm (hz i) (h _ _) (h' _ _) (h _ _) (h' _ _)
  obtain ⟨m, hm⟩ := hn
  have h3 : ∀ k : ℕ, z (0 + 2 * k) = z 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [← ih]; rw [← h2 (0 + 2 * k)]; congr 1; push_cast; ring
  apply hz 0
  rw [← h3 (m + 1)]; congr 1
  have : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hm]; exact ZMod.natCast_self n
  push_cast at this ⊢; linear_combination this

/-- A point of the plane as a complex number. -/
def zc (P : Pt) : ℂ := ⟨P 0, P 1⟩

lemma zc_dist (P Q : Pt) : dist P Q = ‖zc P - zc Q‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), dist_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [zc]; ring

open ComplexConjugate in
lemma zc_circ {X P U : Pt} (h : dist X P = dist X U) :
    (zc X - zc P) * conj (zc U - zc P) + conj (zc X - zc P) * (zc U - zc P) = (zc U - zc P) * conj (zc U - zc P) := by
  rw [dist_eq_iff] at h
  apply Complex.ext <;> simp [zc]
  · linear_combination h
  · ring

open ComplexConjugate in
lemma zc_cr {A B C D : Pt} (h : cr A B C D ≠ 0) :
    conj (zc B - zc A) * (zc D - zc C) ≠ (zc B - zc A) * conj (zc D - zc C) := by
  intro h'; apply h
  have := congrArg Complex.im h'
  simp [zc] at this; rw [cr]; linarith

open ComplexConjugate in
/-- The isogonal condition at one corner, in complex form. -/
lemma zc_ang {U V W P Q : Pt} {e : ℝ} (h1 : 0 < e * cr V U V P) (h2 : 0 < e * cr V Q V W) (h : ∠ U V P = ∠ Q V W) :
    (zc V - zc P) * (zc V - zc P - (zc Q - zc P)) * conj (zc U - zc P - (zc V - zc P)) * conj (zc W - zc P - (zc V - zc P)) =
      conj (zc V - zc P) * conj (zc V - zc P - (zc Q - zc P)) * (zc U - zc P - (zc V - zc P)) * (zc W - zc P - (zc V - zc P)) := by
  have n1 : cr V U V P ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact h1.false
  have n2 : cr V Q V W ≠ 0 := by intro h; rw [h, mul_zero] at h2; exact h2.false
  rw [ang_eq _ _ _ _ _ _ n1 n2] at h
  have h3 : dot V U V P * cr V Q V W = dot V Q V W * cr V U V P := by
    have e0 : e ≠ 0 := by rintro rfl; rw [zero_mul] at h1; exact h1.false
    have a1 : |e| * |cr V U V P| = e * cr V U V P := by rw [← abs_mul, abs_of_pos h1]
    have a2 : |e| * |cr V Q V W| = e * cr V Q V W := by rw [← abs_mul, abs_of_pos h2]
    apply mul_left_cancel₀ e0; linear_combination |e| * h - dot V U V P * a2 + dot V Q V W * a1
  simp only [dot, cr] at h3
  apply Complex.ext <;> simp [zc]
  · ring
  · linear_combination -2 * h3

/-- `X` is equally far from `P`, `U`, `V`: the circumcenter of `PUV` when `P`, `U`, `V` are not on a line. -/
def Circ (X P U V : Pt) : Prop := dist X P = dist X U ∧ dist X P = dist X V

/-- The corners `A i` are the corners of a convex polygon, in this order: every side has all the other corners strictly on
one side of it, and this is the same side (left or right) for all the sides. -/
def ConvexPoly {n : ℕ} (A : ZMod n → Pt) : Prop :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ i k, k ≠ i → k ≠ i + 1 → 0 < e * cr (A i) (A (i + 1)) (A i) (A k)

/-- A point of the interior of a convex polygon is strictly on the inner side of every side. -/
lemma inner_side {ι : Type*} {A : ι → Pt} {U V X : Pt} {e : ℝ} (he : e = 1 ∨ e = -1) (hUV : U ≠ V) (h : ∀ k, 0 ≤ e * cr U V U (A k))
    (hX : X ∈ interior (convexHull ℝ (Set.range A))) : 0 < e * cr U V U X := by
  have h1 : ∀ Y ∈ convexHull ℝ (Set.range A), 0 ≤ e * cr U V U Y := by
    intro Y hY
    have : convexHull ℝ (Set.range A) ⊆ {Y | 0 ≤ e * cr U V U Y} := by
      apply convexHull_min
      · rintro _ ⟨k, rfl⟩; exact h k
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq] at *
        have : e * cr U V U (a • x + b • y) = a * (e * cr U V U x) + b * (e * cr U V U y) := by
          simp [cr]; linear_combination (-(e * ((V 0 - U 0) * (-U 1) - (V 1 - U 1) * (-U 0)))) * hab
        rw [this]; positivity
    exact this hY
  have hn : 0 < (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 := by
    have := dist_pos.2 hUV.symm
    rw [← dist_sq]; positivity
  have e2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨W, hW⟩ : ∃ W : Pt, W = !₂[-(e * (V 1 - U 1)), e * (V 0 - U 0)] := ⟨_, rfl⟩
  have hf : Filter.Tendsto (fun t : ℝ => X - t • W) (nhds 0) (nhds X) := by
    have : Continuous (fun t : ℝ => X - t • W) := by fun_prop
    simpa using this.tendsto 0
  have h2 := hf.eventually (mem_interior_iff_mem_nhds.1 hX)
  obtain ⟨t, ht, t0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  have h3 := h1 _ ht
  have h4 : e * cr U V U (X - t • W) = e * cr U V U X - t * ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) := by
    rw [hW]; simp [cr]; linear_combination -t * ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * e2
  have : 0 < t * ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) := mul_pos t0 hn
  linarith

lemma main {n : ℕ} [NeZero n] (hn : Odd n) (n3 : 3 ≤ n) (A : ZMod n → Pt) (P Q : Pt) (hA : ConvexPoly A)
    (hP : P ∈ interior (convexHull ℝ (Set.range A))) (hQ : Q ∈ interior (convexHull ℝ (Set.range A)))
    (hang : ∀ i, ∠ (A (i - 1)) (A i) P = ∠ Q (A i) (A (i + 1)))
    (p q : ℕ → ZMod n → Pt) (p1 : p 1 = A) (q1 : q 1 = A)
    (hp : ∀ j, 1 ≤ j → j < n → ∀ i, cr P (p j i) P (p j (i + 1)) ≠ 0 ∧ Circ (p (j + 1) i) P (p j i) (p j (i + 1)))
    (hq : ∀ j, 1 ≤ j → j < n → ∀ i, cr Q (q j i) Q (q j (i + 1)) ≠ 0 ∧ Circ (q (j + 1) i) Q (q j i) (q j (i + 1))) :
    ∃ OP OQ : Pt, (∀ i k, dist OP (p n i) = dist OP (p n k)) ∧ (∀ i k, dist OQ (q n i) = dist OQ (q n k)) ∧
      (∀ O, (∀ i k, dist O (p n i) = dist O (p n k)) → O = OP) ∧ (∀ O, (∀ i k, dist O (q n i) = dist O (q n k)) → O = OQ) ∧
      Para OP OQ P Q := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, he, hconv⟩ := hA
  have e0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have one : (1 : ZMod (N + 1)) ≠ 0 := by
    have : Fact (1 < N + 1) := ⟨by omega⟩
    exact one_ne_zero
  have two : (2 : ZMod (N + 1)) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod (N + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have AA : ∀ i, A i ≠ A (i + 1) := by
    intro i h
    have := hconv i (i + 2) (by intro h; apply two; linear_combination h) (by intro h; apply one; linear_combination h)
    rw [h] at this; simp [cr] at this
  have sd : ∀ X ∈ interior (convexHull ℝ (Set.range A)), ∀ i, 0 < e * cr (A i) (A (i + 1)) (A i) X := by
    intro X hX i
    refine inner_side he (AA i) (fun k => ?_) hX
    by_cases h1 : k = i
    · subst h1; simp [cr]
    · by_cases h2 : k = i + 1
      · subst h2; exact le_of_eq (by rw [cr]; ring)
      · exact (hconv i k h1 h2).le
  have AP : ∀ X ∈ interior (convexHull ℝ (Set.range A)), ∀ i, zc (A i) - zc X ≠ 0 := by
    intro X hX i h
    have := sd X hX i
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp [zc] at h0 h1
    rw [cr, show X 0 - A i 0 = 0 by linarith, show X 1 - A i 1 = 0 by linarith] at this
    simp at this
  have key := assemble (n := N + 1) (N := N) (a := fun i => zc (A i) - zc P) (d := fun j i => zc (p (j + 1) i) - zc P) (zc Q - zc P)
    (fun j i => zc (q (j + 1) i) - zc Q) rfl (AP P hP) (fun i => by rw [sub_sub_sub_cancel_right]; exact AP Q hQ i) ?_ ?_ (by simp [p1]) ?_ ?_
    (by funext i; simp [q1]) ?_ ?_
  · obtain ⟨m, k1, k2, k3, k4⟩ := key
    have uP := fun O h => center_uniq hn (p (N + 1)) (fun i h => k2 i (by simp only [h])) O
      !₂[P 0 + (m * (zc Q - zc P)).re, P 1 + (m * (zc Q - zc P)).im] h
    have uQ := fun O h => center_uniq hn (q (N + 1)) (fun i h => k4 i (by simp only [h])) O
      !₂[Q 0 - (starRingEnd ℂ m * (zc Q - zc P)).re, Q 1 - (starRingEnd ℂ m * (zc Q - zc P)).im] h
    have z1 : zc !₂[P 0 + (m * (zc Q - zc P)).re, P 1 + (m * (zc Q - zc P)).im] = zc P + m * (zc Q - zc P) := by
      apply Complex.ext <;> simp [zc]
    have z2 : zc !₂[Q 0 - (starRingEnd ℂ m * (zc Q - zc P)).re, Q 1 - (starRingEnd ℂ m * (zc Q - zc P)).im] =
        zc Q - starRingEnd ℂ m * (zc Q - zc P) := by
      apply Complex.ext <;> simp [zc]
    have y1 : ∀ i k, dist !₂[P 0 + (m * (zc Q - zc P)).re, P 1 + (m * (zc Q - zc P)).im] (p (N + 1) i) =
        dist !₂[P 0 + (m * (zc Q - zc P)).re, P 1 + (m * (zc Q - zc P)).im] (p (N + 1) k) := by
      intro i k; rw [dist_comm, zc_dist, dist_comm, zc_dist, z1]; have := k1 i k
      rwa [sub_sub, sub_sub] at this
    have y2 : ∀ i k, dist !₂[Q 0 - (starRingEnd ℂ m * (zc Q - zc P)).re, Q 1 - (starRingEnd ℂ m * (zc Q - zc P)).im] (q (N + 1) i) =
        dist !₂[Q 0 - (starRingEnd ℂ m * (zc Q - zc P)).re, Q 1 - (starRingEnd ℂ m * (zc Q - zc P)).im] (q (N + 1) k) := by
      intro i k; rw [dist_comm, zc_dist, dist_comm, zc_dist, z2]; have := k3 i k
      rwa [sub_add, sub_add] at this
    refine ⟨_, _, y1, y2, fun O h => uP O h y1, fun O h => uQ O h y2, ?_⟩
    simp [Para, cr, zc]; ring
  · intro i
    refine zc_ang (e := -e) ?_ ?_ (hang i)
    · have := sd P hP (i - 1); rw [sub_add_cancel] at this
      have h2 : cr (A i) (A (i - 1)) (A i) P = -cr (A (i - 1)) (A i) (A (i - 1)) P := by rw [cr, cr]; ring
      rw [h2]; linarith
    · have := sd Q hQ i
      have h2 : cr (A i) Q (A i) (A (i + 1)) = -cr (A i) (A (i + 1)) (A i) Q := by rw [cr, cr]; ring
      rw [h2]; linarith
  · intro i
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    apply zc_cr
    have := hconv i (i - 1) (by intro h; apply one; linear_combination -h) (by intro h; apply two; linear_combination -h)
    intro h; rw [show cr (A i) (A (i + 1)) (A i) (A (i - 1)) = -cr (A i) (A (i - 1)) (A i) (A (i + 1)) by rw [cr, cr]; ring, h] at this
    simp at this
  · intro j hj i; exact zc_cr (hp (j + 1) (by omega) (by omega) i).1
  · intro j hj i; have := (hp (j + 1) (by omega) (by omega) i).2; exact ⟨zc_circ this.1, zc_circ this.2⟩
  · intro j hj i; exact zc_cr (hq (j + 1) (by omega) (by omega) i).1
  · intro j hj i; have := (hq (j + 1) (by omega) (by omega) i).2; exact ⟨zc_circ this.1, zc_circ this.2⟩

/-- **TST 2025, problem 3.** Let `A 1, …, A 2025` be the corners of a convex polygon (indices modulo 2025), and let
`P ≠ Q` be points of its interior with `∠ A(i-1) A(i) P = ∠ Q A(i) A(i+1)` for all `i`. Let `p 1 = q 1 = A`, and for
`1 ≤ j < 2025` let `p (j+1) i` be the circumcenter of `P`, `p j i`, `p j (i+1)` and `q (j+1) i` the circumcenter of `Q`,
`q j i`, `q j (i+1)`. Then

(a) the corners `p 2025 i` are on one circle, and so are the corners `q 2025 i`; the centers `OP`, `OQ` are unique;

(b) if `OP ≠ OQ`, then `OP OQ ∥ PQ`.

Readings. All the circumcenters in the statement must exist, so the triangles that are used are not degenerate; this is part
of the hypotheses `hp`, `hq` (only the rounds up to 2025 are used). "The circumcenter of the polygon" is the only point with
the same distance from all corners. "Parallel" includes the case in which `OP` and `OQ` are on the line `PQ` itself, which
happens, for example, when the figure is symmetric in the line `PQ`. -/
theorem tst2025_p3 (A : ZMod 2025 → Pt) (P Q : Pt) (hA : ConvexPoly A) (hPQ : P ≠ Q)
    (hP : P ∈ interior (convexHull ℝ (Set.range A))) (hQ : Q ∈ interior (convexHull ℝ (Set.range A)))
    (hang : ∀ i, ∠ (A (i - 1)) (A i) P = ∠ Q (A i) (A (i + 1)))
    (p q : ℕ → ZMod 2025 → Pt) (p1 : p 1 = A) (q1 : q 1 = A)
    (hp : ∀ j, 1 ≤ j → j < 2025 → ∀ i, cr P (p j i) P (p j (i + 1)) ≠ 0 ∧ Circ (p (j + 1) i) P (p j i) (p j (i + 1)))
    (hq : ∀ j, 1 ≤ j → j < 2025 → ∀ i, cr Q (q j i) Q (q j (i + 1)) ≠ 0 ∧ Circ (q (j + 1) i) Q (q j i) (q j (i + 1))) :
    ((∃! O, ∀ i k, dist O (p 2025 i) = dist O (p 2025 k)) ∧ (∃! O, ∀ i k, dist O (q 2025 i) = dist O (q 2025 k))) ∧
    ∀ OP OQ : Pt, (∀ i k, dist OP (p 2025 i) = dist OP (p 2025 k)) → (∀ i k, dist OQ (q 2025 i) = dist OQ (q 2025 k)) →
      OP ≠ OQ → Para OP OQ P Q := by
  obtain ⟨O, U, h1, h2, h3, h4, h5⟩ := main (by decide) (by norm_num) A P Q hA hP hQ hang p q p1 q1 hp hq
  refine ⟨⟨⟨O, h1, h3⟩, ⟨U, h2, h4⟩⟩, ?_⟩
  intro OP OQ k1 k2 _
  rw [h3 OP k1, h4 OQ k2]; exact h5

#print axioms tst2025_p3
