import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
namespace ProjectiveVarieties.Hodge.MvPolynomialIdealCondition
variable {F V ι : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : F →L[ℂ] V →L[ℂ] V) (degreeEqMonomial : V)
def submoduleMatrix_23 : Prop := ∀ W : Submodule ℂ V, degreeEqMonomial ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
def ProjectiveVarietiesCondition_60 (D : V →L[ℂ] V) (φ : F → F) : Prop := D degreeEqMonomial = 0 ∧ ∀ ξ, D * e ξ - e ξ * D = e (φ ξ)
def ProjectiveVarietiesCondition_61 (K : V →L[ℂ] V) (l : F → ℂ) : Prop := K degreeEqMonomial = 0 ∧ ∀ ξ, e ξ * K + K * e ξ = l ξ • 1
variable {e degreeEqMonomial} {D D' K K' Γ : V →L[ℂ] V} {φ φ' : F → F} {l l' : F → ℂ}

theorem submoduleEqM (c : submoduleMatrix_23 e degreeEqMonomial) {Z : V →L[ℂ] V} (h0 : Z degreeEqMonomial = 0) (h : ∀ ξ, ∃ Y : V →L[ℂ] V, Z * e ξ = Y * Z) : Z = 0 :=
  ContinuousLinearMap.ext fun u => (c Z.ker h0 fun ξ u m => by
    obtain ⟨Y, a⟩ := h ξ
    exact (DFunLike.congr_fun a u).trans ((congrArg Y m).trans (map_zero Y))).ge Submodule.mem_top
theorem contDiffAtEqFderiv_2 (c : submoduleMatrix_23 e degreeEqMonomial) (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) (b : ProjectiveVarietiesCondition_60 e degreeEqMonomial D' φ') {ψ : F → F} (g0Impl : Γ degreeEqMonomial = degreeEqMonomial) (g : ∀ ξ, Γ * e ξ = e (ψ ξ) * Γ)
    (h : ∀ ξ, ψ (φ ξ) = φ' (ψ ξ)) : Γ * D = D' * Γ := sub_eq_zero.1 <| submoduleEqM c (by simp [a.1, b.1, g0Impl]) fun ξ => ⟨e (ψ ξ), by
  have := g (φ ξ)
  rw [h] at this
  linear_combination (norm := skip) Γ * a.2 ξ - b.2 (ψ ξ) * Γ + this + g ξ * D - D' * g ξ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel⟩
theorem ProjectiveVarietiesCondition_60.ext (c : submoduleMatrix_23 e degreeEqMonomial) (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) (b : ProjectiveVarietiesCondition_60 e degreeEqMonomial D' φ') (h : ∀ ξ, φ ξ = φ' ξ) : D = D' := by
  simpa using contDiffAtEqFderiv_2 (Γ := 1) (ψ := id) c a b rfl (fun _ => rfl) h
theorem ProjectiveVarietiesCondition_60.congr (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) (h : ∀ ξ, φ ξ = φ' ξ) : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ' := funext h ▸ a
theorem ProjectiveVarietiesCondition_60.add (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) (b : ProjectiveVarietiesCondition_60 e degreeEqMonomial D' φ') : ProjectiveVarietiesCondition_60 e degreeEqMonomial (D + D') fun ξ => φ ξ + φ' ξ :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_add, ← a.2, ← b.2]; noncomm_ring⟩
theorem ProjectiveVarietiesCondition_60.smul (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) (c : ℂ) : ProjectiveVarietiesCondition_60 e degreeEqMonomial (c • D) fun ξ => c • φ ξ :=
  ⟨by simp [a.1], fun ξ => by rw [map_smul, ← a.2, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
theorem ProjectiveVarietiesCondition_60.existsCharZeroIsAlgClosed (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) : ProjectiveVarietiesCondition_60 e degreeEqMonomial (-D) fun ξ => -φ ξ := by simpa using a.smul (-1)
theorem ProjectiveVarietiesCondition_60.lieSub (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) (b : ProjectiveVarietiesCondition_60 e degreeEqMonomial D' φ') : ProjectiveVarietiesCondition_60 e degreeEqMonomial (D * D' - D' * D) fun ξ => φ (φ' ξ) - φ' (φ ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_sub, ← a.2, ← b.2, ← b.2, ← a.2]; noncomm_ring⟩
theorem ProjectiveVarietiesCondition_60.mprInProof [Fintype ι] {D : ι → V →L[ℂ] V} {φ : ι → F → F} (a : ∀ j, ProjectiveVarietiesCondition_60 e degreeEqMonomial (D j) (φ j)) : ProjectiveVarietiesCondition_60 e degreeEqMonomial (∑ j, D j) fun ξ => ∑ j, φ j ξ :=
  ⟨by simp [fun j => (a j).1], fun ξ => by simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, fun j => (a j).2 ξ]⟩
theorem ProjectiveVarietiesCondition_61.mul (eeImpl : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0) (a : ProjectiveVarietiesCondition_61 e degreeEqMonomial K l) (ζ : F) : ProjectiveVarietiesCondition_60 e degreeEqMonomial (e ζ * K) fun ξ => l ξ • ζ :=
  ⟨by simp [a.1], fun ξ => by
    rw [map_smul]
    linear_combination (norm := skip) e ζ * a.2 ξ - eeImpl ξ ζ * K
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    abel⟩
theorem ProjectiveVarietiesCondition_61.ext (c : submoduleMatrix_23 e degreeEqMonomial) (a : ProjectiveVarietiesCondition_61 e degreeEqMonomial K l) (b : ProjectiveVarietiesCondition_61 e degreeEqMonomial K' l') (h : ∀ ξ, l ξ = l' ξ) : K = K' :=
  sub_eq_zero.1 <| submoduleEqM c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    linear_combination (norm := skip) a.2 ξ - b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    rw [h]
    abel⟩
theorem ProjectiveVarietiesCondition_61.gramEqDet (a : ProjectiveVarietiesCondition_61 e degreeEqMonomial K l) (b : ProjectiveVarietiesCondition_61 e degreeEqMonomial K' l') (s t : ℂ) : ProjectiveVarietiesCondition_61 e degreeEqMonomial (s • (K + t • K')) fun ξ => s * (l ξ + t * l' ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by
    linear_combination (norm := skip) s • a.2 ξ + (s * t) • b.2 ξ
    simp only [mul_add (e ξ), add_mul _ _ (e ξ), smul_mul_assoc, mul_smul_comm]
    module⟩
theorem ProjectiveVarietiesCondition_61.mprInProof [Fintype ι] {K : ι → V →L[ℂ] V} {l : ι → F → ℂ} (a : ∀ j, ProjectiveVarietiesCondition_61 e degreeEqMonomial (K j) (l j)) (w : ι → ℂ) :
    ProjectiveVarietiesCondition_61 e degreeEqMonomial (∑ j, w j • K j) fun ξ => ∑ j, l j ξ * w j :=
  ⟨by simp [fun j => (a j).1], fun ξ => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, fun j => (a j).2 ξ,
      Finset.sum_smul, smul_smul, mul_comm]⟩
theorem ProjectiveVarietiesCondition_61.wt (c : submoduleMatrix_23 e degreeEqMonomial) (b : ProjectiveVarietiesCondition_61 e degreeEqMonomial K l) (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D φ) (s : ℂ) (h : ∀ ξ, l (φ ξ) = -s * l ξ) : D * K - K * D = s • K :=
  sub_eq_zero.1 <| submoduleEqM c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    have := b.2 (φ ξ)
    rw [h, ← a.2] at this
    linear_combination (norm := skip) D * b.2 ξ - b.2 ξ * D - this - s • b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    module⟩
theorem mvPolynomialPolynomial_2 {X : V →L[ℂ] V} {c : ℂ} (a : D * X - X * D = c • X) (s : ℂ) : (D - s • 1) * X - X * (D - s • 1) = c • X := by
  rw [← a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel
theorem ac {x x' y y' : V →L[ℂ] V} (a : x * y + y * x = 0) (b : x * y' + y' * x = 0) (c : x' * y + y * x' = 0) (d : x' * y' + y' * x' = 0)
    (r s t u : ℂ) : r • (x + s • x') * t • (y + u • y') + t • (y + u • y') * r • (x + s • x') = 0 := by
  linear_combination (norm := skip) (r * t) • a + (r * t * u) • b + (r * t * s) • c + (r * t * s * u) • d
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  module
theorem aevalElim {x y : V →L[ℂ] V} (a : x * y + y * x = 0) {u : V} (b : y u = 0) : y (x u) = 0 := by simpa [b] using DFunLike.congr_fun a u
theorem self {x : V →L[ℂ] V} (a : x * x + x * x = 0) (u : V) : x (x u) = 0 := by
  simpa [← two_smul ℂ] using DFunLike.congr_fun a u
theorem prodIdentity_5 (h0 : D degreeEqMonomial = 0) (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, D * x - x * D = x) : D (L.prod degreeEqMonomial) = (L.length : ℂ) • L.prod degreeEqMonomial := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    have a := DFunLike.congr_fun (h x List.mem_cons_self) (L.prod degreeEqMonomial)
    simp only [_root_.sub_apply, mul_apply_eq_comp, ih fun y m => h y (List.mem_cons_of_mem _ m), map_smul] at a
    simp only [List.prod_cons, mul_apply_eq_comp, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 a
theorem prodEqZero (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, x * K + K * x = 0) (h0 : K degreeEqMonomial = 0 ∨ K ∈ L) : K (L.prod degreeEqMonomial) = 0 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    by_cases a : K = x
    · subst a
      exact self (h K List.mem_cons_self) _
    · exact aevalElim (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)) (h0.imp_right fun m => (List.mem_cons.1 m).resolve_left a))
theorem vIdentity_56 (c : submoduleMatrix_23 e degreeEqMonomial) (a : ProjectiveVarietiesCondition_60 e degreeEqMonomial D id) {v : V} (h : D v = 0) : ∃ s : ℂ, v = s • degreeEqMonomial := by
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ V, ∀ u, H u = D u := ⟨D, fun _ => rfl⟩
  have key : ∀ ξ (k : ℕ), H.eigenspace k ≤ (⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)).comap (e ξ : V →ₗ[ℂ] V) := fun ξ k u m => by
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Module.End.mem_eigenspace_iff, hH] at *
    have := DFunLike.congr_fun (a.2 ξ) u
    simp only [_root_.sub_apply, mul_apply_eq_comp, m, map_smul, id] at this
    rw [Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 this
  have top := c ((ℂ ∙ degreeEqMonomial) ⊔ ⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun ξ u m =>
    Submodule.mem_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (key ξ 0 (by simp [hH, a.1]))) (iSup_le fun k => key ξ _) m)
  obtain ⟨_, m, w, m', rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := v)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine ⟨s, add_eq_left.2 (Submodule.disjoint_def.1 (H.eigenspaces_iSupIndep 0) w (by simpa [hH, a.1] using h) ?_)⟩
  exact (iSup_le fun k => le_iSup₂_of_le (f := fun μ (_ : μ ≠ 0) => H.eigenspace μ) ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl : _ ≤ _) m'
theorem aevalNeIdeal {a a' b' : ι → V →L[ℂ] V} (v : ∀ u, (∀ j, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • degreeEqMonomial) (h1 : ∀ j, a j * a' j + a' j * a j = 1)
    (h2 : ∀ j k, j ≠ k → a' j * a k + a k * a' j = 0) (h3 : ∀ j k, a' j * a' k + a' k * a' j = 0) (h4 : ∀ j k, a' j * b' k + b' k * a' j = 0)
    (L : List ι) (n : L.Nodup) : ∀ u, (∀ j ∈ L, a j u = 0) → (∀ j ∉ L, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • (L.map a).prod degreeEqMonomial := by
  induction L with
  | nil => exact fun u _ x y => v u (fun j => x j List.not_mem_nil) y
  | cons j L ih =>
    intro u x y z
    obtain ⟨n1, n2Impl⟩ := List.nodup_cons.1 n
    obtain ⟨s, hs⟩ := ih n2Impl (a' j u) (fun k m => aevalElim (h2 j k fun q => n1 (q ▸ m)) (x k (List.mem_cons_of_mem _ m))) (fun k m => by
      by_cases q : k = j
      · exact q ▸ self (h3 k k) u
      · exact aevalElim (h3 j k) (y k fun r => (List.mem_cons.1 r).elim q m)) fun k => aevalElim (h4 j k) (z k)
    exact ⟨s, by simpa [x j List.mem_cons_self, hs] using (DFunLike.congr_fun (h1 j) u).symm⟩

def AdImpl (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (X Y : V →L[ℂ] V) : Prop := ∀ u v, q (X u) v = q u (Y v)
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {X X' Y Y' : V →L[ℂ] V}
theorem AdImpl.mul (a : AdImpl q X Y) (b : AdImpl q X' Y') : AdImpl q (X * X') (Y' * Y) := fun u v => (a _ v).trans (b u _)
theorem AdImpl.intermediateFieldGt (a : AdImpl q X Y) (b : AdImpl q X' Y') : AdImpl q (X - X') (Y - Y') := fun u v => by simp [a u v, b u v]
theorem AdImpl.mprInProof [Fintype ι] {X Y : ι → V →L[ℂ] V} (a : ∀ j, AdImpl q (X j) (Y j)) : AdImpl q (∑ j, X j) (∑ j, Y j) := fun u v => by simp [fun j => a j u v]
theorem AdImpl.mulMemOfReal (a : AdImpl q X X) (b : AdImpl q Y Y) : AdImpl q ((1 / 2 : ℂ) • (X - I • Y)) ((1 / 2 : ℂ) • (X + I • Y)) ∧
    AdImpl q ((1 / 2 : ℂ) • (X + I • Y)) ((1 / 2 : ℂ) • (X - I • Y)) := by
  constructor <;> intro u v <;> simp [a u v, b u v, map_ofNat, sub_eq_add_neg]

variable {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (w : Fin n → ℂ)
def filterInProof (s : ℂ) : (Fin n → ℂ) →L[ℝ] ℂ := (1 / 2 : ℂ) • (ξ + s • ξ ∘L (I • ContinuousLinearMap.id ℝ _))
theorem filterEqAdd (s : ℂ) : filterInProof ξ s w = 1 / 2 * (ξ w + s * ξ (I • w)) := rfl
theorem smulSmulIMulIEq : I • I • w = -w := by rw [smul_smul, I_mul_I, neg_one_smul]
theorem smImpl (c : ℂ) : ξ (c • w) = c.re * ξ w + c.im * ξ (I • w) := by
  have : c • w = c.re • w + c.im • I • w := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    linear_combination -(re_add_im c) * w j
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
theorem subringInProof_170 : filterInProof ξ (-I) (I • w) = I * filterInProof ξ (-I) w ∧ filterInProof ξ I (I • w) = -I * filterInProof ξ I w := by
  simp only [filterEqAdd, smulSmulIMulIEq, map_neg]
  constructor <;> linear_combination 1 / 2 * ξ (I • w) * I_mul_I
theorem mulEqSubring : ∑ j, filterInProof ξ (-I) (Pi.single j 1) * w j = filterInProof ξ (-I) w ∧ ∑ j, filterInProof ξ I (Pi.single j 1) * starRingEnd ℂ (w j) = filterInProof ξ I w := by
  constructor <;> conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  · rw [smImpl, (subringInProof_170 _ _).1]
    linear_combination -(re_add_im (w j)) * filterInProof ξ (-I) (Pi.single j 1)
  · rw [smImpl, (subringInProof_170 _ _).2, ← re_add_im (starRingEnd ℂ (w j)), conj_re, conj_im, ofReal_neg]
    ring

theorem starRingEndMapNegEq (j : Fin n) : totalDegreeEqElim j w = w j := rfl
theorem starRingEndIdentity_2 : cjImpl ξ w = starRingEnd ℂ (ξ w) := rfl
theorem mapNegSmulCommEq (X : E n →L[ℝ] E n) : normLeSingle X (I • w) = -(I • normLeSingle X w) := by
  show (1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w)) = -(I • (1 / 2 : ℝ) • (X w + I • X (I • w)))
  rw [smulSmulIMulIEq, map_neg, smul_comm I, smul_add I, smulSmulIMulIEq, ← smul_neg, smul_neg I]
  congr 1
  abel
theorem idealSpan (j : Fin n) : filterInProof (totalDegreeEqElim j) (-I) w = w j ∧ filterInProof (totalDegreeEqElim j) I w = 0 ∧ filterInProof (cjImpl (totalDegreeEqElim j)) (-I) w = 0 ∧ filterInProof (cjImpl (totalDegreeEqElim j)) I w = starRingEnd ℂ (w j) := by
  simp only [filterEqAdd, starRingEndIdentity_2, starRingEndMapNegEq, Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * starRingEnd ℂ (w j) * I_mul_I
  · linear_combination -1 / 2 * starRingEnd ℂ (w j) * I_mul_I
variable (G : NormedAddCommGroupNormedSpaceCond n V) (X : E n →L[ℝ] E n)
theorem addIdentity_426 : G.lieLeNorm w = (1 / 2 : ℂ) • (G.i w + -I • G.i (I • w)) := by rw [NormedAddCommGroupNormedSpaceCond.lieLeNorm, neg_smul, sub_eq_add_neg]
theorem condInrFilterGt : ProjectiveVarietiesCondition_61 G.e G.degreeEqMonomial (G.i w) fun ξ => ξ w := ⟨G.hValueEqZero_10 w, fun ξ => G.condInr ξ w⟩
theorem submatrixEqMul : ProjectiveVarietiesCondition_61 G.e G.degreeEqMonomial (G.lieLeNorm w) fun ξ => filterInProof ξ (-I) w := addIdentity_426 w G ▸ (condInrFilterGt w G).gramEqDet (condInrFilterGt _ G) _ _
theorem filterGt_8 : ProjectiveVarietiesCondition_61 G.e G.degreeEqMonomial (G.singleInProof_2 w) fun ξ => filterInProof ξ I w := (condInrFilterGt w G).gramEqDet (condInrFilterGt _ G) _ _
theorem uniformPointsSucc : ProjectiveVarietiesCondition_60 G.e G.degreeEqMonomial (∑ j, G.e (totalDegreeEqElim j ∘L X) * G.a' j) fun ξ => filterInProof ξ (-I) ∘L X :=
  (ProjectiveVarietiesCondition_60.mprInProof fun j => (submatrixEqMul _ G).mul G.eeImpl _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (mulEqSubring ξ (X y)).1
theorem dbImpl : ProjectiveVarietiesCondition_60 G.e G.degreeEqMonomial (∑ j, G.e (cjImpl (totalDegreeEqElim j) ∘L X) * G.b' j) fun ξ => filterInProof ξ I ∘L X :=
  (ProjectiveVarietiesCondition_60.mprInProof fun j => (filterGt_8 _ G).mul G.eeImpl _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (mulEqSubring ξ (X y)).2
theorem ddImpl : ProjectiveVarietiesCondition_60 G.e G.degreeEqMonomial (G.aevalEqPolynomial X) fun ξ => ξ ∘L X := by
  rw [NormedAddCommGroupNormedSpaceCond.aevalEqPolynomial, Finset.sum_add_distrib]
  refine ((uniformPointsSucc G X).add (dbImpl G X)).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show filterInProof ξ (-I) (X y) + filterInProof ξ I (X y) = ξ (X y)
  simp only [filterEqAdd]
  ring
theorem sumSubDistribSubEqAddNegGt : ProjectiveVarietiesCondition_60 G.e G.degreeEqMonomial G.N fun ξ => -I • ξ ∘L Jm n := by
  rw [NormedAddCommGroupNormedSpaceCond.N, Finset.sum_sub_distrib, sub_eq_add_neg]
  refine ((uniformPointsSucc G (.id ℝ _)).add (dbImpl G (.id ℝ _)).existsCharZeroIsAlgClosed).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show filterInProof ξ (-I) y + -filterInProof ξ I y = -I * ξ (I • y)
  simp only [filterEqAdd]
  ring
theorem filterIdentity : filterInProof (-I • ξ ∘L Jm n) (-I) w = filterInProof ξ (-I) w ∧ filterInProof (-I • ξ ∘L Jm n) I w = -filterInProof ξ I w := by
  have : ∀ y, (-I • ξ ∘L Jm n) y = -I * ξ (I • y) := fun _ => rfl
  simp only [filterEqAdd, this, smulSmulIMulIEq, map_neg]
  constructor
  · linear_combination -1 / 2 * ξ w * I_mul_I
  · linear_combination 1 / 2 * ξ w * I_mul_I
theorem boxConditionTheoreEq : G.h = G.aevalEqPolynomial (.id ℝ _) - (n : ℂ) • 1 := by
  rw [NormedAddCommGroupNormedSpaceCond.h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  rfl
theorem mulIdentity_60 (j : Fin n) : G.N * G.a j - G.a j * G.N = G.a j := ((sumSubDistribSubEqAddNegGt G).2 _).trans (congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * (I * y j) = y j
  linear_combination -y j * I_mul_I))
theorem mulIdentity (j : Fin n) : G.N * G.b j - G.b j * G.N = (-1 : ℂ) • G.b j := ((sumSubDistribSubEqAddNegGt G).2 _).trans ((congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * starRingEnd ℂ (I * y j) = -1 * starRingEnd ℂ (y j)
  rw [map_mul, conj_I]
  linear_combination starRingEnd ℂ (y j) * I_mul_I)).trans (map_smul _ _ _))
theorem aaImpl (j : Fin n) : G.a j * G.a' j + G.a' j * G.a j = 1 := ((submatrixEqMul _ G).2 _).trans (by simp [(idealSpan _ j).1])
theorem bbImpl (j : Fin n) : G.b j * G.b' j + G.b' j * G.b j = 1 := ((filterGt_8 _ G).2 _).trans (by simp [(idealSpan _ j).2.2.2])
theorem submoduleMatrixProjectiveVarieties : AdImpl G.q (G.lieLeNorm w) (G.singleInProof_2 w) ∧ AdImpl G.q (G.singleInProof_2 w) (G.lieLeNorm w) := AdImpl.mulMemOfReal (G.submoduleMatrix_20 _) (G.submoduleMatrix_20 _)
end ProjectiveVarieties.Hodge.MvPolynomialIdealCondition

namespace ProjectiveVarieties.Hodge
open MvPolynomialIdealCondition
theorem submoduleMatrixCycMap : DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition := by
  intro instNoIndexOfNat _ n V _ _ _ G
  have c : submoduleMatrix_23 G.e G.degreeEqMonomial := G.cyc
  have d1 := ddImpl G (.id ℝ _)
  have mem : ∀ {p : (V →L[ℂ] V) → Prop}, (∀ j, p (G.a j)) → ∀ x ∈ List.ofFn fun j => G.e (totalDegreeEqElim j), p x := fun h => List.forall_mem_ofFn_iff.2 h
  refine ⟨fun ξ w => ⟨((submatrixEqMul w G).2 ξ).trans (by simp only [filterEqAdd, neg_mul, ← sub_eq_add_neg]), (filterGt_8 w G).2 ξ, (submoduleMatrixProjectiveVarieties w G).1,
      (submatrixEqMul w G).ext c (ProjectiveVarietiesCondition_61.mprInProof (fun j => submatrixEqMul _ G) w) fun ξ => (mulEqSubring ξ w).1.symm⟩, fun X => (ddImpl G X).2, fun X => (ddImpl G X).1,
    fun A X X' h => ⟨contDiffAtEqFderiv_2 c (ddImpl G X) (ddImpl G X') (G.hEqInProof_13 A) (G.hMulIdentity_3 A) fun ξ => congrArg (ξ ∘L ·) h, fun l => ?_⟩,
    (sumSubDistribSubEqAddNegGt G).ext c ((ddImpl G _).smul _) fun _ => rfl, boxConditionTheoreEq G, fun j => ?_, ?_, ?_, ?_,
    fun j => ⟨prodEqZero _ (mem fun k => G.eeImpl _ _) (.inr (List.mem_ofFn.2 ⟨j, rfl⟩)), prodEqZero _ (mem fun k => ((filterGt_8 _ G).2 _).trans (by simp [(idealSpan _ k).2.1])) (.inl (filterGt_8 _ G).1)⟩,
    fun u h => ?_, fun X => ⟨((sumSubDistribSubEqAddNegGt G).lieSub (uniformPointsSucc G _)).ext c ((uniformPointsSucc G _).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_, ?_,
      ((ddImpl G _).smul _).ext c (((uniformPointsSucc G _).add (dbImpl G _).existsCharZeroIsAlgClosed).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_⟩⟩
  · have a : ∀ y, normLeSingle X (A y) = A (normLeSingle X' y) := DFunLike.congr_fun
      ((((instNoIndexOfNat n).1 A l).2.2.2.1 X).2.symm.trans ((congrArg normLeSingle h).trans (((instNoIndexOfNat n).1 A l).2.2.2.1 X').1))
    have b : ∀ (ξ : E n →L[ℝ] ℂ) s, (filterInProof ξ s ∘L normLeSingle X) ∘L A = filterInProof (ξ ∘L A) s ∘L normLeSingle X' := fun ξ s => ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, filterEqAdd, a, l (normLeSingle X' y)]
    exact ⟨contDiffAtEqFderiv_2 c (uniformPointsSucc G _) (uniformPointsSucc G _) (G.hEqInProof_13 A) (G.hMulIdentity_3 A) fun ξ => b ξ _,
      contDiffAtEqFderiv_2 c (dbImpl G _).existsCharZeroIsAlgClosed (dbImpl G _).existsCharZeroIsAlgClosed (G.hEqInProof_13 A) (G.hMulIdentity_3 A) fun ξ => (ContinuousLinearMap.neg_comp _ _).trans (congrArg Neg.neg (b ξ I))⟩
  · rw [boxConditionTheoreEq]
    exact ⟨(mulIdentity_60 G j).trans (one_smul _ _).symm, mulIdentity G j, (submatrixEqMul _ G).wt c (sumSubDistribSubEqAddNegGt G) _ fun ξ => by simp [(filterIdentity ξ _).1, -neg_smul],
      (filterGt_8 _ G).wt c (sumSubDistribSubEqAddNegGt G) _ fun ξ => by simp [(filterIdentity ξ _).2, -neg_smul], mvPolynomialPolynomial_2 ((d1.2 _).trans (one_smul _ _).symm) _, mvPolynomialPolynomial_2 ((d1.2 _).trans (one_smul _ _).symm) _,
      mvPolynomialPolynomial_2 ((submatrixEqMul _ G).wt c d1 _ fun ξ => by simp) _, mvPolynomialPolynomial_2 ((filterGt_8 _ G).wt c d1 _ fun ξ => by simp) _⟩
  · refine AdImpl.mprInProof fun j => ?_
    have e : G.a j * G.a' j - G.b j * G.b' j = G.b' j * G.b j - G.a' j * G.e (cjImpl (cjImpl (totalDegreeEqElim j))) := by
      rw [show cjImpl (cjImpl (totalDegreeEqElim j)) = totalDegreeEqElim j from ContinuousLinearMap.ext fun y => conj_conj _, eq_sub_of_add_eq (aaImpl G j), eq_sub_of_add_eq (bbImpl G j)]
      exact sub_sub_sub_cancel_left _ _ _
    have := (AdImpl.mul (G.ofRealIdentity_5 (totalDegreeEqElim j)) (submoduleMatrixProjectiveVarieties (Pi.single j 1) G).1).intermediateFieldGt (AdImpl.mul (G.ofRealIdentity_5 (cjImpl (totalDegreeEqElim j))) (submoduleMatrixProjectiveVarieties (Pi.single j 1) G).2)
    exact fun u v => (this u v).trans (congrArg (fun Z : V →L[ℂ] V => G.q u (Z v)) e.symm)
  · exact (prodIdentity_5 (sumSubDistribSubEqAddNegGt G).1 _ (mem (mulIdentity_60 G))).trans (by rw [List.length_ofFn]; rfl)
  · rw [boxConditionTheoreEq]
    exact sub_eq_zero.2 ((prodIdentity_5 d1.1 _ (mem fun j => d1.2 _)).trans (by rw [List.length_ofFn]; rfl))
  · rw [NormedAddCommGroupNormedSpaceCond.top, List.ofFn_eq_map]
    refine aevalNeIdeal (a := G.a) (a' := G.a') (b' := G.b') (fun u x y => vIdentity_56 c d1 (by simp [NormedAddCommGroupNormedSpaceCond.aevalEqPolynomial, x, y])) (aaImpl G)
      (fun j k m => (add_comm _ _).trans (((submatrixEqMul _ G).2 _).trans (by simp [(idealSpan _ k).1, m.symm]))) (fun j k => ?_) (fun j k => ?_) _ (List.nodup_finRange n) u
      (fun j _ => (h j).1) (fun j m => (m (List.mem_finRange j)).elim) fun j => (h j).2
    all_goals
      simp only [NormedAddCommGroupNormedSpaceCond.a', addIdentity_426]
      exact ac (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _ _
  · show -I * filterInProof ξ (-I) (normLeSingle X (I • y)) - filterInProof (-I • ξ ∘L Jm n) (-I) (normLeSingle X y) = -2 * filterInProof ξ (-I) (normLeSingle X y)
    rw [mapNegSmulCommEq, map_neg, (subringInProof_170 _ _).1, (filterIdentity _ _).1]
    linear_combination filterInProof ξ (-I) (normLeSingle X y) * I_mul_I
  · rw [NormedAddCommGroupNormedSpaceCond.flipCondition_2, ← Finset.sum_neg_distrib]
    refine AdImpl.mprInProof fun j => ?_
    have e : G.b' j * G.e (cjImpl (totalDegreeEqElim j) ∘L normLeSingle X) = -(G.e (cjImpl (totalDegreeEqElim j) ∘L normLeSingle X) * G.b' j) := eq_neg_of_add_eq_zero_right (((filterGt_8 _ G).2 _).trans (by
      have := (idealSpan (normLeSingle X (Pi.single j 1)) j).2.2.1
      simp only [filterEqAdd, ContinuousLinearMap.comp_apply, mapNegSmulCommEq, map_neg, mul_neg, neg_mul] at this ⊢
      rw [this, zero_smul]))
    exact e ▸ AdImpl.mul (G.ofRealIdentity_5 (totalDegreeEqElim j ∘L normLeSingle X)) (submoduleMatrixProjectiveVarieties (Pi.single j 1) G).1
  · show -I * ξ (I • X y - X (I • y)) = 2 * (filterInProof ξ (-I) (normLeSingle X y) + -filterInProof ξ I (normLeSingle X y))
    have : I • normLeSingle X y = (1 / 2 : ℝ) • (I • X y - X (I • y)) := by
      show I • (1 / 2 : ℝ) • (X y + I • X (I • y)) = _
      rw [smul_comm, smul_add, smulSmulIMulIEq, sub_eq_add_neg]
    simp only [filterEqAdd, this, map_smul, real_smul]
    push_cast
    ring
end ProjectiveVarieties.Hodge
