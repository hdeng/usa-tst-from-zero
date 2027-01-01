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

/-- A point `X` of a tangent line `TR` of the circle with center `E`, `S` the touch point. -/
lemma tang {E T R S X : Pt} (hne : R ≠ T) (h1 : OnLine S R T) (h2 : Perp E S R T) (hX : OnLine X T R) :
    (cr T X T E) ^ 2 = dist E S ^ 2 * ((X 0 - T 0) ^ 2 + (X 1 - T 1) ^ 2) := by
  have h3 := foot_dist hne ⟨h1, h2⟩
  have hp : 0 < dist R T := dist_pos.2 hne
  rw [eq_div_iff hp.ne'] at h3
  have h4 : dist E S ^ 2 * dist R T ^ 2 = (cr R T R E) ^ 2 := by rw [← mul_pow, h3, sq_abs]
  generalize dist E S = s at *
  have n : dist R T ^ 2 ≠ 0 := by positivity
  rw [dist_sq] at h4 n
  apply mul_left_cancel₀ n
  simp only [cr, OnLine] at *
  obtain ⟨p, hp⟩ : ∃ p, p = R 0 - T 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = R 1 - T 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = E 0 - T 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = E 1 - T 1 := ⟨_, rfl⟩
  have hK : s ^ 2 * (p ^ 2 + q ^ 2) = (p * d - q * c) ^ 2 := by rw [hp, hq, hc, hd, h4]; ring
  rw [← hp, ← hq] at hX ⊢
  rw [← hc, ← hd]
  generalize X 0 - T 0 = x at *
  generalize X 1 - T 1 = y at *
  linear_combination (q*c^2*x - 2*p*c*d*x - q*d^2*x + p*c^2*y + 2*q*c*d*y - p*d^2*y)*hX + (-x^2 - y^2)*hK

/-- The figure in numbers: `M = (0,0)`, `B = (-1,0)`, `C = (1,0)`, `A = (a,h)`, centers `(-1/2,e)`, `(1/2,f)`, `b = AC/AB`. -/
lemma nums {a h b e f t0 t1 x y o0 o1 w0 w1 : ℝ} (h0 : h ≠ 0) (a0 : a ≠ 0) (b0 : 0 < b)
    (hb : (a - 1) ^ 2 + h ^ 2 = b ^ 2 * ((a + 1) ^ 2 + h ^ 2))
    (he : 2 * h * e = a ^ 2 + h ^ 2 + a) (hf : 2 * h * f = a ^ 2 + h ^ 2 - a)
    (ht0 : 1 / 2 = t0 + b * (-1 / 2 - t0)) (ht1 : f = t1 + b * (e - t1)) (t10 : t1 ≠ 0) (hxy : x ≠ y)
    (hx : ((x - t0) * (e - t1) - (0 - t1) * (-1 / 2 - t0)) ^ 2 = (1 / 4 + e ^ 2) * ((x - t0) ^ 2 + (0 - t1) ^ 2))
    (hy : ((y - t0) * (e - t1) - (0 - t1) * (-1 / 2 - t0)) ^ 2 = (1 / 4 + e ^ 2) * ((y - t0) ^ 2 + (0 - t1) ^ 2))
    (hw1 : (w0 - t0) ^ 2 + (w1 - t1) ^ 2 = (w0 - x) ^ 2 + (w1 - 0) ^ 2)
    (hw2 : (w0 - t0) ^ 2 + (w1 - t1) ^ 2 = (w0 - y) ^ 2 + (w1 - 0) ^ 2)
    (ho1 : (o0 - a) ^ 2 + (o1 - h) ^ 2 = (o0 + 1) ^ 2 + (o1 - 0) ^ 2)
    (ho2 : (o0 - a) ^ 2 + (o1 - h) ^ 2 = (o0 - 1) ^ 2 + (o1 - 0) ^ 2) :
    (∃ l0 l1, (∀ u v, (2 * (a * u + h * v) = a ^ 2 + h ^ 2 ∧
        b * ((-1 - a) * (u - a) + (0 - h) * (v - h)) = (u - a) * (1 - a) + (v - h) * (0 - h)) ↔ u = l0 ∧ v = l1) ∧
      (l0 - o0) ^ 2 + (l1 - o1) ^ 2 - ((o0 - a) ^ 2 + (o1 - h) ^ 2) =
        (l0 - w0) ^ 2 + (l1 - w1) ^ 2 - ((w0 - t0) ^ 2 + (w1 - t1) ^ 2)) ∧
      (4 * a * b ≠ 1 - b ^ 2 → o1 ≠ w1) := by
  have b1 : 1 - b ≠ 0 := by
    intro h; have : b = 1 := by linarith
    subst this; apply a0; linarith
  have bp : 1 + b ≠ 0 := by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + b) * a - (1 - b) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 + b) - (1 - b) * a := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = a ^ 2 + h ^ 2 := ⟨_, rfl⟩
  have m0 : m ≠ 0 := by rw [hm]; positivity
  have h2 : h ^ 2 = D * Q / ((1 - b) * (1 + b)) := by
    field_simp; rw [hD, hQ]; linear_combination hb
  have D0 : D ≠ 0 := by rintro h; rw [h, zero_mul, zero_div] at h2; exact h0 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have Q0 : Q ≠ 0 := by rintro h; rw [h, mul_zero, zero_div] at h2; exact h0 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have em : m = (2 * a * (1 + b ^ 2) - (1 - b) * (1 + b)) / ((1 - b) * (1 + b)) := by
    rw [hm, h2]; field_simp; rw [hD, hQ]; ring
  have et0 : t0 = (1 + b) / (2 * (1 - b)) := by field_simp; linarith
  have et1 : h * t1 = -Q / (2 * (1 + b)) := by
    have : h * t1 = (m - a - b * (m + a)) / (2 * (1 - b)) := by
      field_simp; rw [hm]; linear_combination hf - b * he - 2 * h * ht1
    rw [this, em]; field_simp; rw [hQ]; ring
  have ee : h * (e - t1) = a / (1 - b) := by
    have : h * (e - t1) = (m + a) / 2 + Q / (2 * (1 + b)) := by
      have : h * (e - t1) = h * e - h * t1 := by ring
      rw [this, et1, hm]; field_simp; linear_combination (1 + b) * he
    rw [this, em]; field_simp; rw [hQ]; ring
  have er : h ^ 2 * (1 / 4 + e ^ 2) = m * a / ((1 - b) * (1 + b)) := by
    have : h ^ 2 * (1 / 4 + e ^ 2) = (h ^ 2 + (m + a) ^ 2) / 4 := by
      rw [hm]; linear_combination (2 * h * e + (a ^ 2 + h ^ 2 + a)) / 4 * he
    rw [this, h2, em]; field_simp; rw [hQ, hD]; ring
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * a * (1 + b ^ 2) - (1 - b) * (1 + b) := ⟨_, rfl⟩
  have key : ∀ z, ((z - t0) * (e - t1) - (0 - t1) * (-1 / 2 - t0)) ^ 2 = (1 / 4 + e ^ 2) * ((z - t0) ^ 2 + (0 - t1) ^ 2) →
      z ^ 2 = P ^ 2 / (4 * a * (1 - b) ^ 2 * (1 + b) * D) := by
    intro z hz
    have h3 : h ^ 2 * ((z - t0) * (h * (e - t1)) + h * t1 * (-1 / 2 - t0)) ^ 2 =
        h ^ 2 * (1 / 4 + e ^ 2) * (h ^ 2 * (z - t0) ^ 2 + (h * t1) ^ 2) := by linear_combination h ^ 4 * hz
    rw [er, ee, et1, et0, h2, em] at h3
    have h4 : Q ^ 2 * (z ^ 2 * (4 * a * (1 - b) ^ 2 * (1 + b) * D) - P ^ 2) = 0 := by
      have h6 := congrArg (fun t => 4 * (1 - b) ^ 4 * (1 + b) ^ 4 * t) (sub_eq_zero.2 h3)
      simp only [mul_zero] at h6
      rw [← h6]; field_simp; rw [hP, hD, hQ]; ring
    have h5 := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 Q0)
    field_simp; linarith
  have ex := key x hx
  have ey := key y hy
  have exy : y = -x := by
    have : (x - y) * (x + y) = 0 := by linear_combination ex - ey
    linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)]
  have x0 : x ≠ 0 := by rintro rfl; apply hxy; rw [exy]; ring
  have w00 : w0 = 0 := by
    rw [exy] at hw2; apply mul_left_cancel₀ x0; linear_combination (hw1 - hw2) / 4
  have o00 : o0 = 0 := by linear_combination -(ho1 - ho2) / 4
  subst w00 o00
  have ew : h * w1 = -((1 + b) - 2 * a * (1 - b)) * P / (4 * a * (1 - b) ^ 2 * (1 + b)) := by
    have h3 : 2 * (h * w1) * (h * t1) = h ^ 2 * t0 ^ 2 + (h * t1) ^ 2 - h ^ 2 * x ^ 2 := by linear_combination -h ^ 2 * hw1
    rw [et1, et0, ex, h2] at h3
    have h6 : h * w1 = -((1 + b) / Q) * (2 * (h * w1) * (-Q / (2 * (1 + b)))) := by field_simp
    rw [h6, h3]; field_simp; rw [hP, hD, hQ]; ring
  have eo : h * o1 = (m - 1) / 2 := by rw [hm]; linear_combination -ho1 / 2
  have hd : h * (o1 - w1) = (4 * a * b - (1 - b ^ 2)) / (4 * a * (1 - b) ^ 2) := by
    have : h * (o1 - w1) = h * o1 - h * w1 := by ring
    rw [this, ew, eo, em, hP]; field_simp; ring
  constructor
  · refine ⟨a - (1 - b) * m / (2 * (1 + b)), h - Q * m / (2 * h * (1 + b)), ?_, ?_⟩
    · intro u v
      constructor
      · rintro ⟨e1, e2⟩
        have hu : u - a = -((1 - b) * m / (2 * (1 + b))) := by
          field_simp; rw [hm]; linear_combination (1 - b) * e1 - 2 * e2
        have hv : v - h = -(Q * m / (2 * h * (1 + b))) := by
          have : (1 - b) * h * (v - h) = Q * (u - a) := by rw [hQ]; linear_combination e2
          rw [hu] at this; apply mul_left_cancel₀ (mul_ne_zero b1 h0); rw [this]; field_simp
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩
        constructor
        · field_simp; rw [hQ, hm]; ring
        · field_simp; rw [hQ]; ring
    · have h3 : 2 * (h * (o1 - w1)) * (h ^ 2 - Q * m / (2 * (1 + b))) = h ^ 2 * (x ^ 2 - 1) := by
        rw [hd, ex, h2, em]; field_simp; rw [hD, hP]; ring
      have h4 : 2 * (o1 - w1) * (h - Q * m / (2 * h * (1 + b))) = x ^ 2 - 1 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 h0); rw [← h3]; field_simp
      linear_combination h4 * (-1) - ho1 + hw1
  · intro hne h; rw [h, sub_self, mul_zero, eq_comm, div_eq_zero_iff] at hd
    rcases hd with hd | hd
    · exact hne (by linarith)
    · exact absurd hd (by positivity)


/-- `ℓ₁ = KS` touches the circle with center `O` through `S` at `S` and the circle with center `U` through `S'` at `S'`;
`ℓ₂ = KR` touches the first circle at `R` and the second one at `R'`. The two lines are different and meet at `K`, and the
centers are on the same side of `ℓ₁` and on the same side of `ℓ₂`: these are the two common external tangents. -/
def ExtTangents (K O U S S' R R' : Pt) : Prop :=
  cr K S K R' ≠ 0 ∧ (Perp O S S K ∧ OnLine S' S K ∧ Perp U S' S K) ∧ (Perp U R' R' K ∧ OnLine R R' K ∧ Perp O R R' K) ∧
    dist O R = dist O S ∧ dist U S' = dist U R' ∧ 0 < cr K S K O * cr K S K U ∧ 0 < cr K R' K O * cr K R' K U

/-- The common external tangents meet at the center of the stretch that sends the first circle to the second. -/
lemma ext_core (T A O B B' U A' : Pt) (eT : T = !₂[0, 0]) (eA : A = !₂[1, 0]) (hAB : cr T A T B ≠ 0)
    (h1 : Perp O A A T) (h2 : OnLine B' B T) (h3 : Perp O B' B T) (h4 : dist O B' = dist O A)
    (h5 : Perp U B B T) (h6 : OnLine A' A T) (h7 : Perp U A' A T) (h8 : dist U A' = dist U B)
    (s1 : 0 < cr T A T O * cr T A T U) (s2 : 0 < cr T B T O * cr T B T U) :
    ∃ β, 0 < β ∧ U = hom T β O ∧ dist U B = β * dist O A := by
  obtain ⟨o, h, rfl⟩ := pt_eq O
  obtain ⟨b0, b1, rfl⟩ := pt_eq B
  obtain ⟨c, s, rfl⟩ := pt_eq B'
  obtain ⟨u0, u, rfl⟩ := pt_eq U
  obtain ⟨a, a', rfl⟩ := pt_eq A'
  rw [dist_eq_iff] at h4 h8
  subst eT eA
  simp [OnLine, Perp, cr, dot] at *
  obtain rfl : o = 1 := by linarith
  obtain rfl : u0 = a := by linarith
  subst h6
  have b0' : 0 < b0 ^ 2 + b1 ^ 2 := by positivity
  -- `B' = m B`
  obtain ⟨m, hm⟩ : ∃ m, m = (c * b0 + s * b1) / (b0 ^ 2 + b1 ^ 2) := ⟨_, rfl⟩
  have hm' : m * (b0 ^ 2 + b1 ^ 2) = c * b0 + s * b1 := by rw [hm]; field_simp
  have ec : c = m * b0 := by
    apply mul_left_cancel₀ b0'.ne'; linear_combination (-b0) * hm' + b1 * h2
  have es : s = m * b1 := by
    apply mul_left_cancel₀ b0'.ne'; linear_combination (-b1) * hm' - b0 * h2
  subst ec es
  have k1 : m * (b0 ^ 2 + b1 ^ 2) = b0 + h * b1 := by linear_combination -h3
  have k2 : m ^ 2 * (b0 ^ 2 + b1 ^ 2) = 1 := by linear_combination 2 * m * k1 - h4
  have m0 : m ≠ 0 := by rintro rfl; simp at k2
  have h0 : h ≠ 0 := by rintro rfl; simp at s1
  have k3 : m * b1 = h * (1 + m * b0) := by
    have : m * b1 ≠ 0 := mul_ne_zero m0 hAB
    apply mul_left_cancel₀ this; linear_combination (1 + m * b0) * m * k1 - m * b0 * k2
  have k4 : 1 + m * b0 ≠ 0 := by
    intro h'; rw [h', mul_zero] at k3; exact mul_ne_zero m0 hAB k3
  obtain ⟨w, hw⟩ : ∃ w, w = (b0 * u - b1 * u0) / (b0 ^ 2 + b1 ^ 2) := ⟨_, rfl⟩
  have hw' : w * (b0 ^ 2 + b1 ^ 2) = b0 * u - b1 * u0 := by rw [hw]; field_simp
  have eu0 : u0 = b0 - w * b1 := by
    apply mul_left_cancel₀ b0'.ne'; linear_combination b0 * h5 + b1 * hw'
  have eu : u = b1 + w * b0 := by
    apply mul_left_cancel₀ b0'.ne'; linear_combination b1 * h5 - b0 * hw'
  have k5 : (m * u - w) * (m * u + w) = 0 := by
    rw [eu0] at h8; linear_combination m ^ 2 * h8 + w ^ 2 * k2 + m ^ 2 * (u - b1 + w * b0) * eu
  have k6 : 0 < -(h * w * m) := by
    have e : m ^ 4 * ((b0 * h - b1 * 1) * (b0 * u - b1 * u0)) = -(h * w * m) := by
      rw [← hw']; linear_combination m ^ 2 * w * (b0 * h - b1) * k2 - m * w * k3
    rw [← e]; positivity
  have k7 : m * u + w = 0 := by
    refine (mul_eq_zero.1 k5).resolve_left fun h' => ?_
    have : -(h * w * m) = -(m ^ 2 * (h * u)) := by linear_combination h * m * h'
    have : 0 < m ^ 2 * (h * u) := by positivity
    linarith
  have k8 : w = -h := by
    apply mul_left_cancel₀ k4; linear_combination k7 - m * eu - k3
  have k9 : m * u = h := by linear_combination k7 - k8
  have mp : 0 < m := by
    have : 0 < m * u ^ 2 := by rw [show m * u ^ 2 = h * u by rw [← k9]; ring]; exact s1
    exact pos_of_mul_pos_left this (sq_nonneg u)
  have k10 : m * u0 = 1 := by rw [eu0]; linear_combination -m * b1 * k8 - m * k1 + k2
  refine ⟨1 / m, by positivity, pt_ext ?_ ?_, ?_⟩
  · simp [hom]; field_simp; linear_combination k10
  · simp [hom]; field_simp; linear_combination k9
  · rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq, dist_sq]
    simp; field_simp; rw [eu0, eu, k8]; linear_combination h ^ 2 * k2

lemma ext_center {K O U S S' R R' : Pt} (h : ExtTangents K O U S S' R R') :
    ∃ β, 0 < β ∧ U = hom K β O ∧ dist U R' = β * dist O S := by
  obtain ⟨h0, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, d1, d2⟩ := h
  obtain ⟨T, k, hT, eA, eB⟩ := frame K S (ne_of_cr h0).1.symm
  obtain ⟨β, p, e1, e2⟩ := ext_core (T K) (T S) (T O) (T R') (T R) (T U) (T S') eA eB ((hT.cr_ne ..).2 h0)
    ((hT.perp ..).2 a1) ((hT.onLine ..).2 b2) ((hT.perp ..).2 b3) ((hT.dist ..).2 c1)
    ((hT.perp ..).2 b1) ((hT.onLine ..).2 a2) ((hT.perp ..).2 a3) ((hT.dist ..).2 c2)
    (by rw [hT.cr, hT.cr]; have := mul_pos (mul_pos hT.pos hT.pos) d1; linarith)
    (by rw [hT.cr, hT.cr]; have := mul_pos (mul_pos hT.pos hT.pos) d2; linarith)
  refine ⟨β, p, by rwa [← hT.hom, hT.inj] at e1, ?_⟩
  rw [hT.dist_eq, hT.dist_eq] at e2
  apply mul_left_cancel₀ (Real.sqrt_pos.2 hT.pos).ne'; linear_combination e2

/-- The claim with `M = (0,0)`, `C = (1,0)`, `B = (-1,0)`. -/
lemma core {A B C M E F O W T S S' R R' X Y : Pt} (eM : M = !₂[0, 0]) (eC : C = !₂[1, 0]) (eB : B = !₂[-1, 0])
    (tri : cr A B A C ≠ 0) (hAB : dist A B ≠ dist A C) (hO : dist O A = dist O B ∧ dist O A = dist O C)
    (hE : dist E A = dist E M ∧ dist E B = dist E M) (hF : dist F A = dist F M ∧ dist F C = dist F M)
    (hS : dist E S = dist E M) (hR' : dist F R' = dist F M) (hT : ExtTangents T E F S S' R R')
    (hX : OnLine X T S ∧ OnLine X B C) (hY : OnLine Y T R' ∧ OnLine Y B C) (hXY : cr T X T Y ≠ 0)
    (hW : dist W T = dist W X ∧ dist W T = dist W Y) :
    (∃ L, (∀ K, (dist K A = dist K M ∧ ∠ B A K = ∠ K A C) ↔ K = L) ∧
      dist L O ^ 2 - dist O A ^ 2 = dist L W ^ 2 - dist W T ^ 2) ∧
    (dist B C ^ 2 ≠ 4 * (dist A B * dist A C) → O ≠ W) := by
  obtain ⟨b, b0, e1, e2⟩ := ext_center hT
  have n1 := (ne_of_cr hT.1).1
  have n2 := (ne_of_cr hT.1).2
  obtain ⟨-, ⟨a1, -, -⟩, ⟨-, b2, b3⟩, c1, -, -, -⟩ := hT
  have u1 := tang n1 (by simp [OnLine, cr]) a1 hX.1
  have u2 := tang n2 b2 b3 hY.1
  rw [c1] at u2
  rw [hS, hR'] at e2
  rw [hS] at u1 u2
  have e3 : dist F M ^ 2 = b ^ 2 * dist E M ^ 2 := by rw [e2]; ring
  subst eM eC eB
  obtain ⟨a, h, rfl⟩ := pt_eq A
  obtain ⟨e0, e, rfl⟩ := pt_eq E
  obtain ⟨f0, f, rfl⟩ := pt_eq F
  obtain ⟨o0, o1, rfl⟩ := pt_eq O
  obtain ⟨w0, w1, rfl⟩ := pt_eq W
  obtain ⟨t0, t1, rfl⟩ := pt_eq T
  obtain ⟨x, x1, rfl⟩ := pt_eq X
  obtain ⟨y, y1, rfl⟩ := pt_eq Y
  have hx := hX.2
  have hy := hY.2
  have g0 := congrFun (congrArg WithLp.ofLp e1) 0
  have g1 := congrFun (congrArg WithLp.ofLp e1) 1
  have hAB' : ¬ ((a + 1) ^ 2 + h ^ 2 = (a - 1) ^ 2 + h ^ 2) := by
    intro h'; apply hAB; rw [dist_eq_iff]; simp; linarith
  rw [dist_sq, dist_sq] at e3
  rw [dist_sq] at u1 u2
  simp only [dist_eq_iff] at hO hE hF hW
  simp [hom] at g0 g1
  simp only [cr, OnLine, Matrix.cons_val_zero, Matrix.cons_val_one] at tri hO hE hF hW e3 u1 u2 hx hy hXY
  obtain rfl : x1 = 0 := by linarith
  obtain rfl : y1 = 0 := by linarith
  have h0 : h ≠ 0 := by rintro rfl; apply tri; ring
  have a0 : a ≠ 0 := by rintro rfl; apply hAB'; ring
  obtain rfl : e0 = -1 / 2 := by linarith [hE.2]
  obtain rfl : f0 = 1 / 2 := by linarith [hF.2]
  have he : 2 * h * e = a ^ 2 + h ^ 2 + a := by linear_combination -hE.1
  have hf : 2 * h * f = a ^ 2 + h ^ 2 - a := by linear_combination -hF.1
  have hb : (a - 1) ^ 2 + h ^ 2 = b ^ 2 * ((a + 1) ^ 2 + h ^ 2) := by
    have m0 : a ^ 2 + h ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ m0
    linear_combination 4 * h ^ 2 * e3 - (2 * h * f + (a ^ 2 + h ^ 2 - a)) * hf + b ^ 2 * (2 * h * e + (a ^ 2 + h ^ 2 + a)) * he
  obtain ⟨⟨l0, l1, K1, K2⟩, K3⟩ := nums h0 a0 b0 hb he hf (by linarith) (by linarith) (t0 := t0) (t1 := t1) (x := x) (y := y)
    (o0 := o0) (o1 := o1) (w0 := w0) (w1 := w1)
    (by rintro rfl; apply hXY; ring) (by rintro rfl; apply hXY; ring) (by linear_combination u1) (by linear_combination u2)
    hW.1 hW.2 (by linear_combination hO.1) hO.2
  have d1 : 0 < dist !₂[a, h] !₂[-1, 0] := dist_pos.2 (by intro h'; exact h0 (by simpa using congrFun (congrArg WithLp.ofLp h') 1))
  have d2 : dist !₂[a, h] !₂[1, 0] = b * dist !₂[a, h] !₂[-1, 0] := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq, dist_sq]
    simp; linear_combination hb
  constructor
  · refine ⟨!₂[l0, l1], ?_, ?_⟩
    · intro K
      obtain ⟨u, v, rfl⟩ := pt_eq K
      rw [show (!₂[u, v] = (!₂[l0, l1] : Pt)) ↔ (u = l0 ∧ v = l1) by
        constructor
        · intro h'; exact ⟨by simpa using congrFun (congrArg WithLp.ofLp h') 0, by simpa using congrFun (congrArg WithLp.ofLp h') 1⟩
        · rintro ⟨rfl, rfl⟩; rfl, ← K1]
      have q1 : dist !₂[u, v] !₂[a, h] = dist !₂[u, v] !₂[0, 0] ↔ 2 * (a * u + h * v) = a ^ 2 + h ^ 2 := by
        rw [dist_eq_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> intro h' <;> linear_combination -h'
      rw [q1]
      refine and_congr_right fun h' => ?_
      have hne : !₂[a, h] ≠ (!₂[u, v] : Pt) := by
        intro h2
        have g1 : a = u := by simpa using congrFun (congrArg WithLp.ofLp h2) 0
        have g2 : h = v := by simpa using congrFun (congrArg WithLp.ofLp h2) 1
        subst g1 g2; have : 0 < h ^ 2 := by positivity
        nlinarith [sq_nonneg a]
      have d3 := dist_pos.2 hne
      have q2 : ∠ !₂[-1, 0] !₂[a, h] !₂[u, v] = ∠ !₂[u, v] !₂[a, h] !₂[1, 0] ↔
          Real.cos (∠ !₂[-1, 0] !₂[a, h] !₂[u, v]) = Real.cos (∠ !₂[u, v] !₂[a, h] !₂[1, 0]) :=
        ⟨congrArg _, fun h' => Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg .., EuclideanGeometry.angle_le_pi ..⟩
          ⟨EuclideanGeometry.angle_nonneg .., EuclideanGeometry.angle_le_pi ..⟩ h'⟩
      rw [q2, cos_ang, cos_ang, d2, div_eq_div_iff (by positivity) (by positivity)]
      generalize dist !₂[a, h] !₂[-1, 0] = z1 at *
      generalize dist !₂[a, h] !₂[u, v] = z2 at *
      simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro h'; apply mul_left_cancel₀ (mul_pos d1 d3).ne'; linear_combination h'
      · intro h'; linear_combination (z1 * z2) * h'
    · rw [dist_sq, dist_sq, dist_sq, dist_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination K2
  · intro hne h'
    refine K3 ?_ (by simpa using congrFun (congrArg WithLp.ofLp h') 1)
    intro h4; apply hne
    rw [d2, dist_sq, show 4 * (dist !₂[a, h] !₂[-1, 0] * (b * dist !₂[a, h] !₂[-1, 0])) = 4 * b * dist !₂[a, h] !₂[-1, 0] ^ 2 by ring, dist_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h5 : 1 - b ^ 2 ≠ 0 := by rw [← h4]; positivity
    apply mul_left_cancel₀ h5; linear_combination -4 * b * hb - 4 * h4

/-- **TST 2026, problem 5.** Let `ABC` be a triangle with `AB ≠ AC`, `O` its circumcenter and `M` the midpoint of `BC`. `E`
and `F` are the centers of the circles `ABM` and `ACM`. Their common external tangents meet at `T`: line `TS` touches circle
`ABM` at `S` and circle `ACM` at `S'`, line `TR'` touches circle `ABM` at `R` and circle `ACM` at `R'` (see `ExtTangents`).
These tangents meet line `BC` at `X` and `Y`, `TXY` is a real triangle, and `W` is the center of its circumcircle `ω`.
Then the internal bisector of angle `BAC` and the perpendicular bisector of `AM` meet in exactly one point `L`, and `L` has
the same power with respect to the circumcircle `Γ` of `ABC` and with respect to `ω`: it is on their radical axis.

Readings. A point `K ≠ A` is on the internal bisector line of angle `BAC` exactly when `∠ BAK = ∠ KAC`; here `K ≠ A`
follows from `KA = KM`. The problem says that the triangle is acute and scalene; only `AB ≠ AC` is needed, so only that is
assumed. The radical axis is not defined when the circles are concentric. That really happens (then `ω = Γ`), for acute
scalene triangles too, exactly when `BC² = 4 · AB · AC`; the last part proves that `O ≠ W` in all other cases. -/
theorem tst2026_p5 (A B C M E F O W T S S' R R' X Y : Pt) (tri : cr A B A C ≠ 0) (hAB : dist A B ≠ dist A C)
    (hM : M = midpoint ℝ B C) (hO : dist O A = dist O B ∧ dist O A = dist O C)
    (hE : dist E A = dist E M ∧ dist E B = dist E M) (hF : dist F A = dist F M ∧ dist F C = dist F M)
    (hS : dist E S = dist E M) (hR' : dist F R' = dist F M) (hT : ExtTangents T E F S S' R R')
    (hX : OnLine X T S ∧ OnLine X B C) (hY : OnLine Y T R' ∧ OnLine Y B C) (hXY : cr T X T Y ≠ 0)
    (hW : dist W T = dist W X ∧ dist W T = dist W Y) :
    (∃ L, (∀ K, (dist K A = dist K M ∧ ∠ B A K = ∠ K A C) ↔ K = L) ∧
      dist L O ^ 2 - dist O A ^ 2 = dist L W ^ 2 - dist W T ^ 2) ∧
    (dist B C ^ 2 ≠ 4 * (dist A B * dist A C) → O ≠ W) := by
  have bc : B ≠ C := by rintro rfl; apply tri; simp only [cr]; ring
  have mc : M ≠ C := by rw [hM]; simpa [midpoint_eq_right_iff] using bc
  obtain ⟨J, k, hJ, eM, eC⟩ := frame M C mc
  have eB : J B = !₂[-1, 0] := by
    have := hJ.mid B C
    rw [← hM, eM, eC] at this
    have h0 := congrFun (congrArg WithLp.ofLp this) 0
    have h1 := congrFun (congrArg WithLp.ofLp this) 1
    simp [midpoint_eq_smul_add] at h0 h1
    exact pt_ext (by simp; linarith) (by simp; linarith)
  have ds : ∀ P Q, dist (J P) (J Q) ^ 2 = k * dist P Q ^ 2 := by
    intro P Q; rw [dist_sq, dist_sq]; have := hJ.dot P Q P Q; simp only [dot] at this; linear_combination this
  have hT' : ExtTangents (J T) (J E) (J F) (J S) (J S') (J R) (J R') := by
    obtain ⟨h0, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, d1, d2⟩ := hT
    refine ⟨(hJ.cr_ne ..).2 h0, ⟨(hJ.perp ..).2 a1, (hJ.onLine ..).2 a2, (hJ.perp ..).2 a3⟩,
      ⟨(hJ.perp ..).2 b1, (hJ.onLine ..).2 b2, (hJ.perp ..).2 b3⟩, (hJ.dist ..).2 c1, (hJ.dist ..).2 c2, ?_, ?_⟩
    · rw [hJ.cr, hJ.cr]; have := mul_pos (mul_pos hJ.pos hJ.pos) d1; linarith
    · rw [hJ.cr, hJ.cr]; have := mul_pos (mul_pos hJ.pos hJ.pos) d2; linarith
  obtain ⟨⟨L, K1, K2⟩, K3⟩ := core eM eC eB ((hJ.cr_ne ..).2 tri) (by rwa [Ne, hJ.dist])
    (O := J O) (W := J W) (X := J X) (Y := J Y)
    ⟨(hJ.dist ..).2 hO.1, (hJ.dist ..).2 hO.2⟩ ⟨(hJ.dist ..).2 hE.1, (hJ.dist ..).2 hE.2⟩
    ⟨(hJ.dist ..).2 hF.1, (hJ.dist ..).2 hF.2⟩ ((hJ.dist ..).2 hS) ((hJ.dist ..).2 hR') hT'
    ⟨(hJ.onLine ..).2 hX.1, (hJ.onLine ..).2 hX.2⟩ ⟨(hJ.onLine ..).2 hY.1, (hJ.onLine ..).2 hY.2⟩ ((hJ.cr_ne ..).2 hXY)
    ⟨(hJ.dist ..).2 hW.1, (hJ.dist ..).2 hW.2⟩
  obtain ⟨L, rfl⟩ := hJ.sur L
  constructor
  · refine ⟨L, fun K => ?_, ?_⟩
    · have := K1 (J K); rwa [hJ.dist, hJ.ang, hJ.ang, hJ.inj] at this
    · rw [ds, ds, ds, ds] at K2; apply mul_left_cancel₀ hJ.pos.ne'; linear_combination K2
  · intro hne; rw [Ne, ← hJ.inj]; apply K3
    intro h; apply hne; apply mul_left_cancel₀ hJ.pos.ne'
    rw [ds, hJ.dist_eq, hJ.dist_eq] at h
    linear_combination h + 4 * dist A B * dist A C * Real.sq_sqrt hJ.pos.le

#print axioms tst2026_p5
