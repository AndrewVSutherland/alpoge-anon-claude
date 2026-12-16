import P.SiegelModularVarieties.PureShimuraAssembly.Count

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.N.AddEqOfEqSubTransposePowTheory MvPolynomial
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.CountImpl (ofRealIdentity_5 natDegreeNeEval Germ ClosureAnalyticAtCondition)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (subalgebraInProof_41 mvPolynomialEqAeval)
open PureShimura.N.MatchScalarsInterMemTheory (prodMemF)

section
variable {A W Φ : Type} (ε : ℝ) (H : Φ → ℝ → A → W → Prop) (Res : Φ → A → W → Prop)
def NormedAddCommGroupNormedSpace_2 (𝔊 : Set (A × W)) : Prop := ∃ C : ℝ, ∀ (f : Φ) (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T →
  (∀ p ∈ S, (p, v p) ∈ 𝔊 ∧ H f T p (v p)) → C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res f p (v p')
variable {ε H Res}
theorem NormedAddCommGroupNormedSpace_2.valuationIdentity_6 {n : Type} [Fintype n] {𝔊 : n → Set (A × W)} (h : ∀ i, NormedAddCommGroupNormedSpace_2 ε H Res (𝔊 i)) {matrixInProof_963 : Set (A × W)}
    (hc : ∀ p ∈ matrixInProof_963, ∃ i, p ∈ 𝔊 i) : NormedAddCommGroupNormedSpace_2 ε H Res matrixInProof_963 := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun f X S v hX hS hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => (p, v p) ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc _ (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => (p, v p) ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i f X _ v hX (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩
end

section
variable {X σ κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {φ : X → σ → ℂ}
theorem evalMembership_3 (h : ElimSubmonoidCondition 𝓡 φ) (P : MvPolynomial σ ℂ) : (fun x => eval (φ x) P) ∈ 𝓡 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact 𝓡.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact mul_mem hp (h i)
theorem piApplyEqSumUnivProdIdentityGt [Fintype σ] (h : ElimSubmonoidCondition 𝓡 φ) (A : (σ → ℂ) →ₗ[ℂ] κ → ℂ) : ElimSubmonoidCondition 𝓡 fun x => A (φ x) := by
  classical
  simpa only [← A.pi_apply_eq_sum_univ] using h.prodIdentity_3 fun i => A fun j => if i = j then 1 else 0
theorem subalgebraMembership_4 (i : σ) : (fun x => x i) ∈ subalgebraInProof_41 σ := ⟨MvPolynomial.X i, fun _ => eval_X _⟩
variable (𝓡) in
def divisorsImageImage (Q : X → Prop) : Prop := ∃ (L : Type) (_ : Fintype L) (f : X → L → ℂ), ElimSubmonoidCondition 𝓡 f ∧ ∀ x, Q x ↔ ∀ l, f x l = 0
theorem divisorsImageImage.depGt {Q Q' : X → Prop} (h : divisorsImageImage 𝓡 Q) (h' : divisorsImageImage 𝓡 Q') : divisorsImageImage 𝓡 fun x => Q x ∧ Q' x :=
  let ⟨_, _, f, a, b⟩ := h
  let ⟨_, _, f', a', b'⟩ := h'
  ⟨_, inferInstance, fun x => Sum.elim (f x) (f' x), Sum.rec a a', fun x => (and_congr (b x) (b' x)).trans
    (Sum.forall (p := fun l => Sum.elim (f x) (f' x) l = 0)).symm⟩
theorem valueEqZero_748 [Fintype κ] {A : X → Matrix κ κ ℂ} (h : submonoidInProof_3 𝓡 A) : divisorsImageImage 𝓡 fun x => A x = 0 :=
  ⟨κ × κ, inferInstance, fun x e => A x e.1 e.2, fun e => h e.1 e.2, fun x => Matrix.ext_iff.symm.trans
    (Prod.forall (p := fun e => A x e.1 e.2 = 0)).symm⟩
theorem submonoidConstGt {D : Dt} {v : X → FlipCondition D.n ℂ} (h : submonoidInProof_3 𝓡 v) (x₀ : MatrixMvPolynomialCondition D.n ℝ) : divisorsImageImage 𝓡 fun x => D.DifferentiableOnIccCondition (v x) x₀ :=
  (valueEqZero_748 (((submonoidInProof_3.const _).mul h).mul (submonoidInProof_3.const _))).depGt (valueEqZero_748 (((submonoidInProof_3.const _).mul h).mul (submonoidInProof_3.const _)))
theorem submonoidGt {D : Dt} {v : X → FlipCondition D.n ℂ} (h : submonoidInProof_3 𝓡 v) : submonoidInProof_3 𝓡 fun x => prodMemF (v x) := ((submonoidInProof_3.const _).mul h.algebraicIndependentEqZero).mul (submonoidInProof_3.const _)
end

variable {K : ℕ} {κ : Type}
def SubringMatrixCondition_6 (x : κ → ℂ) : Prop := ∀ k, x k ∈ (⊥ : Subring ℂ)
def MvPolynomialSubgroupCondition_17 (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) : Prop := ∀ ζ, SubringMatrixCondition_6 ζ → SubringMatrixCondition_6 (A ζ)
def matrixMulVecLin_2 (A : κ → Fin K → ℤ) : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ := (Matrix.of fun k j => (A k j : ℂ)).mulVecLin
theorem sumMemMulMemEq (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : matrixMulVecLin_2 A s = natDegreeNeEval A s := rfl
theorem sumMemMulMem_2 (A : κ → Fin K → ℤ) : MvPolynomialSubgroupCondition_17 (matrixMulVecLin_2 A) := fun ζ h k =>
  show ∑ j, (A k j : ℂ) * ζ j ∈ _ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (h j)
theorem singleInProof_24 (j : Fin K) : SubringMatrixCondition_6 (Pi.single j 1) := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
def Box (c : ℝ) (ζ : Fin K → ℂ) : Prop := ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c

theorem ballIdentity (h0 : ClosureAnalyticAtCondition) (δ : ℕ) {ι α : Type} (κ β : Type) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {F : (Fin K → ℂ) → α → ℂ} {𝔉 : Set (Fin K → ℂ)} {c : ℝ} (box : ∀ ζ ∈ 𝔉, Box c ζ)
    (analyticAtGtPolynomial : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉), ElimSubmonoidCondition (subalgebraInProof_14 q) F) {subalgebraInProof_9 : (ι → ℂ) → (Fin K → ℂ) → Prop}
    (hR : divisorsImageImage (subalgebraInProof_41 (ι ⊕ Fin K)) fun x => subalgebraInProof_9 (fun e => x (.inl e)) fun j => x (.inr j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ) (f : β → MvPolynomial α ℂ), 1 ≤ T →
      (∀ k, (f k).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ (∀ k, eval (F (ofRealIdentity_5 p)) (f k) = 0) ∧ subalgebraInProof_9 (fun e => v p e) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ, MvPolynomialSubgroupCondition_17 A ∧ (∀ j k, ‖A (Pi.single j 1) k‖ ≤ T) ∧
        (∀ s ζ, A s = 0 → subalgebraInProof_9 (fun e => v p' e) ζ → subalgebraInProof_9 (fun e => v p' e) (ζ + s)) ∧
        ∀ p ∈ S, subalgebraInProof_9 (fun e => v p' e) p → ∀ k, ‖A p k‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => (∀ k, eval (F (ofRealIdentity_5 ζ)) (f k) = 0) ∧ subalgebraInProof_9 d ζ) (v p') p := by
  classical
  obtain ⟨L, _, r, r1, r2⟩ := hR
  choose R hR using r1
  obtain rfl : subalgebraInProof_9 = SiegelModularVarieties.CountImpl.ValuationSubmonoidCondition R := funext fun d => funext fun ζ => propext ((r2 (Sum.elim d ζ)).trans
    (forall_congr' fun l => Eq.congr_left (hR l _).symm))
  let J : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) ι L κ J β (fun b x => ∏ k, F x k ^ b.1 k) 𝔉 c box
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ => AnalyticAt.fun_pow (analyticAtGtPolynomial q hq k) _) ε hε
  refine ⟨C, fun T S v f hT hf hS hA hc => ?_⟩
  have hE : ∀ ζ, (∀ k, eval (F (ofRealIdentity_5 ζ)) (f k) = 0) ↔ SiegelModularVarieties.CountImpl.MvPolynomialTotalDegreeCondition_2 (fun (b : J) x => ∏ k, F x k ^ b.1 k)
      (fun k b => (f k).coeff b.1) ζ := fun ζ => forall_congr' fun k => by
    rw [eval_eq', Finset.sum_subset (s₂ := J) (fun b hb => Finset.mem_Iic.2 fun i =>
      ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
      (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), ← Finset.sum_coe_sort J]
  simp only [hE] at hS ⊢
  refine hC T S v _ R hT (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l)) hS
    (fun p' hp' => ?_) hc
  obtain ⟨A, a1, a2, a3, a4Impl⟩ := hA p' hp'
  choose B hB using fun k j => Subring.mem_bot.1 (a1 _ (singleInProof_24 j) k)
  obtain rfl : A = matrixMulVecLin_2 B := LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun k => by simpa [matrixMulVecLin_2] using (hB k j).symm)
  exact ⟨B, fun k j => by simpa [← hB] using a2 j k, a3, fun p hp h =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 (a4Impl p hp h)⟩

structure IntSubringIsSymmResData {G : ℕ} {α : Type} (θ : Pt G → α → ℂ) (Λ : (Fin K → ℂ) →ₗ[ℂ] Pt G) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (c₀ : κ → ℂ)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  int : (∀ ζ, SubringMatrixCondition_6 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ MvPolynomialSubgroupCondition_17 A
  subIsSymm : ∀ ζ, (Λ ζ).IsSymm
  inj : Set.InjOn Λ {ζ | A ζ = c₀}
  box : ∀ ζ ∈ 𝔉, A ζ = c₀ ∧ Box c ζ
  par : ∀ ζ, IdealIndRenameBindData (F (ofRealIdentity_5 ζ)) (θ (Λ ζ))
  analyticAtGtPolynomial : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉), ElimSubmonoidCondition (subalgebraInProof_14 q) F
def coreInProof_2 {G : ℕ} {α : Type} (θ : Pt G → α → ℂ) (𝔊 : Set (Pt G)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ Λ A c₀ 𝔉 c F,
  IntSubringIsSymmResData (K := K) (κ := κ) θ Λ A c₀ 𝔉 c F ∧ 𝔊 ⊆ Λ '' 𝔉
structure MemIntSubaResData {D : Dt} {α : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → α → ℂ) (x₀ : MatrixMvPolynomialCondition D.n ℝ) (G : (Fin K → ℂ) → FlipCondition D.n ℂ)
    (Z : (Fin K → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : x₀ ∈ D.X
  int : MvPolynomialSubgroupCondition_17 Z ∧ MvPolynomialSubgroupCondition_17 A
  pm : ∀ (X : Type) (𝓡 : Subalgebra ℂ (X → ℂ)) ζ, ElimSubmonoidCondition 𝓡 ζ → submonoidInProof_3 𝓡 fun x => G (ζ x)
  aut : ∀ ζ, IsUnitCondition D (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = D.e2 (Z s) * G ζ
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • comapIdentity (mvPolynomialEqAeval (G ζ) x₀)‖ ≤ c ∧ ComapIdentitySubmoduleCondition D (G ζ) x₀ (mvPolynomialEqAeval (G ζ) x₀)
  loc : ∀ p ∈ 𝔉, ∀ᶠ ζ in 𝓝 p, (ComapIdentitySubmoduleCondition D (G ζ) x₀ (mvPolynomialEqAeval (G p) x₀) → ζ = p) ∧ ∀ y, ComapIdentitySubmoduleCondition D (G ζ) x₀ y → IdealIndRenameBindData (F (ofRealIdentity_5 ζ)) (θ y)
  analyticAtGtPolynomial : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉), ElimSubmonoidCondition (subalgebraInProof_14 q) F
def commuteInProof {D : Dt} {α : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → α → ℂ) (𝔊 : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ),
  ∃ x₀ G Z A 𝔉 c F, MemIntSubaResData (K := K) (κ := κ) θ x₀ G Z A 𝔉 c F ∧ 𝔊 ⊆ (fun ζ => mvPolynomialEqAeval (G ζ) x₀) '' 𝔉
end MixedShimura.N
