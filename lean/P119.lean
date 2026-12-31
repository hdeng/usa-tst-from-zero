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

/-- `P'` is the mirror image of `P` in line `AB`: the midpoint of `PP'` is on `AB` and `PP' ⟂ AB`. -/
def Mirror (P' P A B : Pt) : Prop := OnLine (midpoint ℝ P P') A B ∧ Perp P P' A B

lemma mirror_iff (P' P A B : Pt) : Mirror P' P A B ↔ cr A B A P + cr A B A P' = 0 ∧ dot P P' A B = 0 := by
  have : cr A B A (midpoint ℝ P P') = (cr A B A P + cr A B A P') / 2 := by
    simp [cr, midpoint_eq_smul_add]; ring
  rw [Mirror, OnLine, this, Perp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

lemma mirror_swap {P' P A B : Pt} (h : Mirror P' P A B) : Mirror P' P B A := by
  rw [mirror_iff] at *
  simp only [cr, dot] at *
  exact ⟨by linear_combination (-1) * h.1 - h.2 * 0, by linear_combination (-1) * h.2⟩

lemma Sim.mirror {T : Pt → Pt} {k : ℝ} (h : Sim T k) (P' P A B : Pt) :
    Mirror (T P') (T P) (T A) (T B) ↔ Mirror P' P A B := by
  rw [mirror_iff, mirror_iff, h.cr, h.cr, h.dot, ← mul_add]
  simp [h.pos.ne']

/-- Mirroring in a line through `A` keeps the distance to `A`. -/
lemma mirror_dist {P' P A B : Pt} (hne : A ≠ B) (h : Mirror P' P A B) : dist A P' = dist A P := by
  rw [mirror_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hN : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
    intro h
    exact hne (pt_ext (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)])
      (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]))
  rw [dist_eq_iff]
  apply mul_left_cancel₀ hN
  simp only [cr, dot] at h1 h2
  obtain ⟨w0, hw0⟩ : ∃ t, t = B 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ t, t = B 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ t, t = P' 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ t, t = P' 1 - A 1 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ t, t = P 0 - A 0 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ t, t = P 1 - A 1 := ⟨_, rfl⟩
  have h1 : w0*(v1+p1)-w1*(v0+p0) = 0 := by subst hw0 hw1 hp0 hp1 hv0 hv1; linear_combination h1
  have h2 : (p0-v0)*w0+(p1-v1)*w1 = 0 := by subst hw0 hw1 hp0 hp1 hv0 hv1; linear_combination h2
  have h3 : (w0^2+w1^2)*(p0^2+p1^2-v0^2-v1^2) = 0 := by
    linear_combination (p1*w0 - v1*w0 - p0*w1 + v0*w1)*h1 + (p0*w0 + v0*w0 + p1*w1 + v1*w1)*h2
  subst hw0 hw1 hp0 hp1 hv0 hv1
  linear_combination h3

lemma refl_dir (p0 p1 u0 u1 v0 v1 w0 w1 : ℝ) (hw : w0^2+w1^2 ≠ 0)
    (h1 : w0*(v1+p1)-w1*(v0+p0) = 0) (h2 : (p0-v0)*w0+(p1-v1)*w1 = 0) :
    p0*(u0*w1+u1*w0)-p1*(u0*w0-u1*w1) = (w0*u0+w1*u1)*v1+(w0*u1-w1*u0)*v0 := by
  have : (w0^2+w1^2)*(p0*(u0*w1+u1*w0)-p1*(u0*w0-u1*w1)-((w0*u0+w1*u1)*v1+(w0*u1-w1*u0)*v0)) = 0 := by
    linear_combination (-u0*w0^2 - u0*w1^2)*h1 + (u1*w0^2 + u1*w1^2)*h2
  linarith [(mul_eq_zero.1 this).resolve_left hw]

lemma nz_sq {A B : Pt} (h : B ≠ A) : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
  intro h'
  exact h (pt_ext (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)])
    (by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]))

/-- The line `XYZ` is horizontal. The center `S` lies on the line through `A` whose direction is
"direction of `AB` plus direction of `AC` minus the vertical direction". -/
lemma axis (A B C Y Z Y' Z' S : Pt) (hAB : B ≠ A) (hAC : C ≠ A) (hY : Y 1 = 0) (hZ : Z 1 = 0)
    (hm : 2 * A 0 = Y 0 + Z 0) (mY : Mirror Y' Y A C) (mZ : Mirror Z' Z A B)
    (hAY : dist A Y = dist A Z) (hS : dist S Y' = dist S Z') (hne : Y' ≠ Z') :
    ∃ l : ℝ, S 0 = A 0 + l * ((B 0 - A 0) * (C 1 - A 1) + (B 1 - A 1) * (C 0 - A 0)) ∧
      S 1 = A 1 - l * ((B 0 - A 0) * (C 0 - A 0) - (B 1 - A 1) * (C 1 - A 1)) := by
  have dY := mirror_dist hAC.symm mY
  have dZ := mirror_dist hAB.symm mZ
  have hd : dist A Y' = dist A Z' := by rw [dY, dZ, hAY]
  rw [mirror_iff] at mY mZ
  simp only [cr, dot] at mY mZ
  have nB := nz_sq hAB
  have nC := nz_sq hAC
  have e1 := refl_dir (Y' 0 - A 0) (Y' 1 - A 1) (B 0 - A 0) (B 1 - A 1) (Y 0 - A 0) (Y 1 - A 1)
    (C 0 - A 0) (C 1 - A 1) nC (by linear_combination mY.1) (by linear_combination mY.2)
  have e2 := refl_dir (Z' 0 - A 0) (Z' 1 - A 1) (C 0 - A 0) (C 1 - A 1) (Z 0 - A 0) (Z 1 - A 1)
    (B 0 - A 0) (B 1 - A 1) nB (by linear_combination mZ.1) (by linear_combination mZ.2)
  have hZ0 : Z 0 - A 0 = -(Y 0 - A 0) := by linarith
  rw [hZ0, hZ] at e2
  rw [hY] at e1
  rw [dist_eq_iff] at hd hS
  set d0 := (B 0 - A 0) * (C 1 - A 1) + (B 1 - A 1) * (C 0 - A 0) with hd0
  set d1 := (B 0 - A 0) * (C 0 - A 0) - (B 1 - A 1) * (C 1 - A 1) with hd1
  have hN : d0 ^ 2 + d1 ^ 2 ≠ 0 := by
    have : d0 ^ 2 + d1 ^ 2 = ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) := by
      rw [hd0, hd1]; ring
    rw [this]; exact mul_ne_zero nB nC
  have f1 : (Y' 0 - Z' 0) * d0 - (Y' 1 - Z' 1) * d1 = 0 := by
    rw [hd0, hd1]; linear_combination e1 - e2
  have f2 : (S 0 - A 0) * (Y' 0 - Z' 0) + (S 1 - A 1) * (Y' 1 - Z' 1) = 0 := by linear_combination (hd - hS) / 2
  have f3 : (S 0 - A 0) * d1 + (S 1 - A 1) * d0 = 0 := by
    have g0 : (Y' 0 - Z' 0) * ((S 0 - A 0) * d1 + (S 1 - A 1) * d0) = 0 := by
      linear_combination d1 * f2 + (S 1 - A 1) * f1
    have g1 : (Y' 1 - Z' 1) * ((S 0 - A 0) * d1 + (S 1 - A 1) * d0) = 0 := by
      linear_combination d0 * f2 - (S 0 - A 0) * f1
    by_contra h
    exact hne (pt_ext (by linarith [(mul_eq_zero.1 g0).resolve_right h]) (by linarith [(mul_eq_zero.1 g1).resolve_right h]))
  refine ⟨((S 0 - A 0) * d0 - (S 1 - A 1) * d1) / (d0 ^ 2 + d1 ^ 2), ?_, ?_⟩
  · field_simp; linear_combination d1 * f3
  · field_simp; linear_combination d0 * f3

/-- A point equally far from three points of a genuine triangle is unique. -/
lemma center_unique (A S P Q R : Pt) (h : cr P Q P R ≠ 0) (h1 : dist A P = dist A Q) (h2 : dist A P = dist A R)
    (h3 : dist S P = dist S Q) (h4 : dist S P = dist S R) : S = A := by
  rw [dist_eq_iff] at *
  simp only [cr] at h
  have f1 : (S 0 - A 0) * (Q 0 - P 0) + (S 1 - A 1) * (Q 1 - P 1) = 0 := by linear_combination (h3 - h1) / 2
  have f2 : (S 0 - A 0) * (R 0 - P 0) + (S 1 - A 1) * (R 1 - P 1) = 0 := by linear_combination (h4 - h2) / 2
  apply pt_ext
  · have : ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)) * (S 0 - A 0) = 0 := by
      linear_combination (R 1 - P 1) * f1 - (Q 1 - P 1) * f2
    linarith [(mul_eq_zero.1 this).resolve_left h]
  · have : ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)) * (S 1 - A 1) = 0 := by
      linear_combination (Q 0 - P 0) * f2 - (R 0 - P 0) * f1
    linarith [(mul_eq_zero.1 this).resolve_left h]

/-- The case in which `X` and `Y` are different, in the frame where `X = (0,0)`, `Y = (1,0)`. -/
lemma core (A B C X Y Z X' Y' Z' S O : Pt) (eX : X = !₂[0, 0]) (eY : Y = !₂[1, 0]) (tri : cr A B A C ≠ 0)
    (hcol : cr X Y X Z = 0)
    (hA : dist A Y = dist A Z) (hB : dist B Z = dist B X) (hC : dist C X = dist C Y)
    (mX : Mirror X' X B C) (mY : Mirror Y' Y C A) (mZ : Mirror Z' Z A B) (hnd : cr X' Y' X' Z' ≠ 0)
    (hS1 : dist S X' = dist S Y') (hS2 : dist S X' = dist S Z')
    (hO1 : dist O A = dist O B) (hO2 : dist O A = dist O C) : dist O S = dist O A := by
  obtain ⟨a1, a2⟩ := ne_of_cr tri
  have a3 : C ≠ B := by rintro rfl; apply tri; simp only [cr]; ring
  have hz : Z 1 = 0 := by rw [eX, eY] at hcol; simpa [cr] using hcol
  have x0 : X 0 = 0 := by rw [eX]; rfl
  have x1 : X 1 = 0 := by rw [eX]; rfl
  have y0 : Y 0 = 1 := by rw [eY]; rfl
  have y1 : Y 1 = 0 := by rw [eY]; rfl
  have dBX := mirror_dist a3.symm mX
  have dCX := mirror_dist a3 (mirror_swap mX)
  have dCY := mirror_dist a2 mY
  have dAY := mirror_dist a2.symm (mirror_swap mY)
  have dAZ := mirror_dist a1.symm mZ
  have dBZ := mirror_dist a1 (mirror_swap mZ)
  have n1 : cr Y' Z' Y' X' ≠ 0 := by intro h; apply hnd; rw [← h]; simp only [cr]; ring
  have n2 : Y' ≠ Z' := by rintro rfl; apply n1; simp [cr]
  have n3 : Z' ≠ X' := by rintro rfl; apply hnd; simp [cr]
  by_cases hZY : Z = Y
  · subst hZY
    -- `X` and `Y` are mirror images in `BC`, so all three mirror images are equally far from `A`
    have : dist A X' = dist A Z := by
      have hm : X' = Z := by
        rw [mirror_iff] at mX
        rw [dist_eq_iff] at hB hC
        simp only [cr, dot, x0, x1, y0, y1] at mX hB hC
        have b0 : B 0 = 1 / 2 := by linarith
        have c0 : C 0 = 1 / 2 := by linarith
        have h5 : C 1 - B 1 ≠ 0 := fun h => a3 (pt_ext (by rw [b0, c0]) (by linarith))
        rw [b0, c0] at mX
        apply pt_ext
        · rw [y0]
          have : (C 1 - B 1) * (X' 0 - 1) = 0 := by linear_combination -mX.1
          linarith [(mul_eq_zero.1 this).resolve_left h5]
        · rw [y1]
          have : (C 1 - B 1) * X' 1 = 0 := by linear_combination mX.2
          exact (mul_eq_zero.1 this).resolve_left h5
      rw [hm]
    have hSA := center_unique A S X' Y' Z' hnd (by rw [this, dAY]) (by rw [this, dAZ]) hS1 hS2
    rw [hSA]
  by_cases hZX : Z = X
  · subst hZX
    have : dist B Y' = dist B Z := by
      have hm : Y' = Z := by
        rw [mirror_iff] at mY
        rw [dist_eq_iff] at hA hC
        simp only [cr, dot, x0, x1, y0, y1] at mY hA hC
        have b0 : A 0 = 1 / 2 := by linarith
        have c0 : C 0 = 1 / 2 := by linarith
        have h5 : A 1 - C 1 ≠ 0 := fun h => a2 (pt_ext (by rw [b0, c0]) (by linarith))
        rw [b0, c0] at mY
        apply pt_ext
        · rw [x0]
          have : (A 1 - C 1) * Y' 0 = 0 := by linear_combination -mY.1
          exact (mul_eq_zero.1 this).resolve_left h5
        · rw [x1]
          have : (A 1 - C 1) * Y' 1 = 0 := by linear_combination mY.2
          exact (mul_eq_zero.1 this).resolve_left h5
      rw [hm]
    have hSA := center_unique B S X' Y' Z' hnd (by rw [this, dBX]) (by rw [dBZ, dBX]) hS1 hS2
    rw [hSA, hO1]
  have z1 : Z 0 ≠ 1 := fun h => hZY (pt_ext (by rw [h, y0]) (by rw [hz, y1]))
  have z0 : Z 0 ≠ 0 := fun h => hZX (pt_ext (by rw [h, x0]) (by rw [hz, x1]))
  have mA : 2 * A 0 = Y 0 + Z 0 := by
    have h := hA
    rw [dist_eq_iff, y0, y1, hz] at h
    have : (Z 0 - 1) * (2 * A 0 - (1 + Z 0)) = 0 := by linear_combination h
    rw [y0]; linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 z1)]
  have mB : 2 * B 0 = Z 0 + X 0 := by
    have h := hB
    rw [dist_eq_iff, x0, x1, hz] at h
    have : Z 0 * (2 * B 0 - Z 0) = 0 := by linear_combination -h
    rw [x0]; linarith [(mul_eq_zero.1 this).resolve_left z0]
  obtain ⟨l, l0, l1⟩ := axis A B C Y Z Y' Z' S a1 a2 y1 hz mA (mirror_swap mY) mZ hA (hS1.symm.trans hS2) n2
  obtain ⟨m, m0, m1⟩ := axis B C A Z X Z' X' S a3 a1.symm hz x1 mB (mirror_swap mZ) mX hB hS2.symm n3
  have E : (S 0 - A 0) * (S 1 - B 1) - (S 1 - A 1) * (S 0 - B 0) =
      -(l * m) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * cr A B A C := by
    rw [show S 0 - B 0 = _ from sub_eq_of_eq_add' m0, show S 1 - B 1 = _ from by rw [m1, sub_sub_cancel_left], l0, l1]
    simp only [cr]; ring
  have E2 : (S 0 - A 0) * (S 0 - B 0) + (S 1 - A 1) * (S 1 - B 1) =
      -(l * m) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * dot C A C B := by
    rw [show S 0 - B 0 = _ from sub_eq_of_eq_add' m0, show S 1 - B 1 = _ from by rw [m1, sub_sub_cancel_left], l0, l1]
    simp only [dot]; ring
  have E3 : ((S 0 - A 0) * (S 1 - B 1) - (S 1 - A 1) * (S 0 - B 0)) * dot C A C B
      = ((S 0 - A 0) * (S 0 - B 0) + (S 1 - A 1) * (S 1 - B 1)) * cr A B A C := by rw [E, E2]; ring
  rw [dist_eq_iff] at hO1 hO2 ⊢
  simp only [cr, dot] at E3 tri
  have F : ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) *
      ((O 0 - S 0) ^ 2 + (O 1 - S 1) ^ 2 - (O 0 - A 0) ^ 2 - (O 1 - A 1) ^ 2) = 0 := by
    linear_combination (-1) * E3 + ((S 1 - A 1)*(C 0 - A 0) - (S 0 - A 0)*(C 1 - A 1))*hO1 +
      (-(S 1 - A 1)*(B 0 - A 0) + (S 0 - A 0)*(B 1 - A 1))*hO2
  linarith [(mul_eq_zero.1 F).resolve_left tri]

/-- The same without a frame. -/
lemma core' (A B C X Y Z X' Y' Z' S O : Pt) (hXY : X ≠ Y) (tri : cr A B A C ≠ 0)
    (hcol : cr X Y X Z = 0)
    (hA : dist A Y = dist A Z) (hB : dist B Z = dist B X) (hC : dist C X = dist C Y)
    (mX : Mirror X' X B C) (mY : Mirror Y' Y C A) (mZ : Mirror Z' Z A B) (hnd : cr X' Y' X' Z' ≠ 0)
    (hS1 : dist S X' = dist S Y') (hS2 : dist S X' = dist S Z')
    (hO1 : dist O A = dist O B) (hO2 : dist O A = dist O C) : dist O S = dist O A := by
  obtain ⟨T, k, hT, eX, eY⟩ := frame X Y hXY
  have := core (T A) (T B) (T C) (T X) (T Y) (T Z) (T X') (T Y') (T Z') (T S) (T O) eX eY ((hT.cr_ne ..).2 tri)
    ((hT.onLine Z X Y).2 hcol) ((hT.dist ..).2 hA) ((hT.dist ..).2 hB) ((hT.dist ..).2 hC)
    ((hT.mirror ..).2 mX) ((hT.mirror ..).2 mY) ((hT.mirror ..).2 mZ) ((hT.cr_ne ..).2 hnd)
    ((hT.dist ..).2 hS1) ((hT.dist ..).2 hS2) ((hT.dist ..).2 hO1) ((hT.dist ..).2 hO2)
  exact (hT.dist ..).1 this

/-- USA TST 2025 Problem 4.
`ABC` is a triangle with circumcenter `O`; `X`, `Y`, `Z` are collinear with `AY = AZ`, `BZ = BX`, `CX = CY`;
`X'`, `Y'`, `Z'` are the mirror images of `X`, `Y`, `Z` in `BC`, `CA`, `AB`. If `X'Y'Z'` is a genuine triangle and
`S` is its circumcenter, then `S` is on the circumcircle of `ABC`.
Reading: `X`, `Y`, `Z` are not all the same point. (If `X = Y = Z` every length condition is empty and the claim is
false.) Two of them may coincide. -/
theorem tst2025_p4 (A B C X Y Z X' Y' Z' S O : Pt) (tri : cr A B A C ≠ 0)
    (hXYZ : ¬(X = Y ∧ Y = Z)) (hcol : Collinear ℝ ({X, Y, Z} : Set Pt))
    (hA : dist A Y = dist A Z) (hB : dist B Z = dist B X) (hC : dist C X = dist C Y)
    (mX : Mirror X' X B C) (mY : Mirror Y' Y C A) (mZ : Mirror Z' Z A B)
    (hnd : ¬Collinear ℝ ({X', Y', Z'} : Set Pt))
    (hS1 : dist S X' = dist S Y') (hS2 : dist S X' = dist S Z')
    (hO1 : dist O A = dist O B) (hO2 : dist O A = dist O C) : dist O S = dist O A := by
  have hcol : cr X Y X Z = 0 := by by_contra h; exact not_col h hcol
  have hnd : cr X' Y' X' Z' ≠ 0 := fun h => hnd (col_of h)
  by_cases h1 : X = Y
  · have h2 : Y ≠ Z := fun h => hXYZ ⟨h1, h⟩
    rw [core' B C A Y Z X Y' Z' X' S O h2 (by rwa [(cr_perm A B C).1]) (by rwa [(cr_perm X Y Z).1]) hB hC hA
      mY mZ mX (by rwa [(cr_perm X' Y' Z').1]) (hS1.symm.trans hS2) hS1.symm (hO1.symm.trans hO2) hO1.symm, hO1]
  · exact core' A B C X Y Z X' Y' Z' S O h1 tri hcol hA hB hC mX mY mZ hnd hS1 hS2 hO1 hO2

#print axioms tst2025_p4
