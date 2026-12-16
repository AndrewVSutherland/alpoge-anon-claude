module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.Const
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.CardinalLeTrdeg
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.IsDomain

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArithmeticCondition_23
open MvPolynomial TensorProduct

namespace PrimeCharPCondition_13

theorem existsHaveIIsDomain (k E K₀ K : Type) [Field k] [Field E] [IsAlgClosed E] [Field K₀] [Field K]
    [Algebra k E] [Algebra E K₀] [Algebra E K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (i' : K →ₐ[E] K₂), ∀ (g₀ : K₀ ≃ₐ[E] K₀) (g : K ≃ₐ[E] K),
        ∃ σ : K₂ →ₐ[E] K₂, (∀ x, σ (i x) = i (g₀ x)) ∧ ∀ y, σ (i' y) = i' (g y) := by
  haveI := CharZeroMvPolynomialCondition.isDomainInProof_4 (E := E) (A := K₀) (B := K)
  letI : Algebra k (FractionRing (K₀ ⊗[E] K)) :=
    ((algebraMap E (FractionRing (K₀ ⊗[E] K))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K₀ ⊗[E] K), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K₀ →ₐ[E] K₀ ⊗[E] K),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K →ₐ[E] K₀ ⊗[E] K),
    fun g₀ g => ?_⟩
  let e : K₀ ⊗[E] K ≃ₐ[E] K₀ ⊗[E] K := Algebra.TensorProduct.congr g₀ g
  let σ : FractionRing (K₀ ⊗[E] K) ≃+* FractionRing (K₀ ⊗[E] K) :=
    IsFractionRing.ringEquivOfRingEquiv (e : K₀ ⊗[E] K ≃+* K₀ ⊗[E] K)
  have hσ : ∀ t, σ (algebraMap (K₀ ⊗[E] K) _ t) = algebraMap _ (FractionRing (K₀ ⊗[E] K)) (e t) := fun t =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ t
  refine ⟨{ (σ : FractionRing (K₀ ⊗[E] K) →+* FractionRing (K₀ ⊗[E] K)) with
    commutes' := fun c => ?_ }, fun x => ?_, fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_apply E (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K))]
    show σ _ = _
    rw [hσ, e.commutes]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (x ⊗ₜ[E] (1 : K))) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (g₀ x ⊗ₜ[E] (1 : K))
    rw [hσ]
    simp [e]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] y)) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] g y)
    rw [hσ]
    simp [e]

theorem rangeIdentity_14 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : κ → ι → F) (u : ι → F) (h : ∀ β : ι → F, (∀ k, ∑ j, β j * A k j = 0) → ∑ j, β j * u j = 0) :
    ∃ ℓ : κ → F, ∀ j, u j = ∑ k, ℓ k * A k j := by
  let f : (ι → F) →ₗ[F] (κ → F) := LinearMap.pi fun k => ∑ j, A k j • LinearMap.proj j
  let g : Module.Dual F (ι → F) := ∑ j, u j • LinearMap.proj j
  have hf : ∀ β k, f β k = ∑ j, β j * A k j := fun β k => by
    simp [f, LinearMap.sum_apply, mul_comm]
  have hg : ∀ β, g β = ∑ j, β j * u j := fun β => by
    simp [g, LinearMap.sum_apply, mul_comm]
  have hmem : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro β hβ
    rw [hg]
    exact h β fun k => by rw [← hf]; exact congrFun (LinearMap.mem_ker.1 hβ) k
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨fun k => φ (Pi.single k 1), fun j => ?_⟩
  have h1 : g (Pi.single j 1) = φ (f (Pi.single j 1)) := by rw [← hφ]; rfl
  have h2 : f (Pi.single j 1) = ∑ k, A k j • Pi.single k 1 := by
    funext k'
    rw [hf]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hg, h2, map_sum] at h1
  simpa [Pi.single_apply, mul_comm] using h1

theorem regAtIdentity {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] (i : L →ₐ[E] M) {n : ℕ} {t : Fin n → L} (ht : IsTranscendenceBasis E t)
    (v : Fin n → Derivation E L L) (hvImpl : ∀ a b, v a (t b) = if a = b then 1 else 0) (D : Derivation E M M)
    (f : L) : D (i f) = ∑ a, D (i (t a)) * i (v a f) := by
  letI : Algebra L M := i.toRingHom.toAlgebra
  haveI : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  exact CharZeroMvPolynomialCondition.algebraMapIdentity_77 ht v hvImpl D f

end PrimeCharPCondition_13

namespace PrimeCharPCondition_13

theorem sumIdentity_9 {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ} (β : Fin n → L)
    (v : Fin n → Derivation E L L) (x : L) : (∑ m, β m • v m) x = ∑ m, β m * v m x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := L) (M := L)) (fun m => β m • v m)
    Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem lamEqZero_3 {E M ι : Type} [Field E] [Field M] [Algebra E M] {g : ℕ} (lam : Fin g → E)
    (w : ι → Fin g → M) (hw : ∀ j, ∑ a, lam a • w j a = 0) {x : Fin g → M}
    (hx : x ∈ Submodule.span M (Set.range w)) : ∑ a, lam a • x a = 0 := by
  let φ : (Fin g → M) →ₗ[M] M := ∑ a, algebraMap E M (lam a) • LinearMap.proj a
  have hφ : ∀ z, φ z = ∑ a, lam a • z a := fun z => by
    simp [φ, LinearMap.sum_apply, Algebra.smul_def]
  have hle : Submodule.span M (Set.range w) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.2 ((hφ _).trans (hw j)))
  exact (hφ x).symm.trans (LinearMap.mem_ker.1 (hle hx))

end PrimeCharPCondition_13

variable (S : UltrafilterTendstoTendstoCharZero) {K K₀ K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

namespace PrimeCharPCondition_13

theorem homogeneousEqSum (i : K₀ →ₐ[S.E] K₂) {n : ℕ} {t : Fin n → K₀} (ht : IsTranscendenceBasis S.E t)
    (v : Fin n → Derivation S.E K₀ K₀) (hvImpl : ∀ a b, v a (t b) = if a = b then 1 else 0)
    (D : Derivation S.E K₂ K₂) (P : S.G.Point K₀) (a : Fin S.ω.g) :
    S.homogeneousRestrictScalars D (S.G.map S.homogeneous (i.restrictScalars S.k) P) a =
      ∑ m, D (i (t m)) * i (S.homogeneousRestrictScalars (v m) P a) := by
  obtain ⟨o, x, ho, hx⟩ := LogForms.Point.existsPointSmul S.homogeneous P
  have inlInProof_59 : S.ω.AevalCondition o fun l => (i.restrictScalars S.k) (x l) :=
    ⟨ho.1, show i (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [CharZeroMvPolynomialCondition.aevalIdentity_21, ho.2.2 j, map_zero]⟩
  simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars]
  rw [S.G.evalIdentity_11 S.homogeneous a _ (S.G.pointGtHIdentityGt S.homogeneous _ hx) inlInProof_59]
  have hv' : ∀ m, S.G.natDegreeIdentity S.homogeneous a ((v m).restrictScalars S.k) P =
      S.ω.value a o x ((v m).restrictScalars S.k) := fun m => S.G.evalIdentity_11 S.homogeneous a _ hx ho
  simp only [hv', LogForms.value, Derivation.restrictScalars_apply, CharZeroMvPolynomialCondition.aevalIdentity_21,
    AlgHom.restrictScalars_apply]
  have hD : ∀ l, D (i (x l)) = ∑ m, D (i (t m)) * i (v m (x l)) := fun l =>
    regAtIdentity i ht v hvImpl D (x l)
  simp only [hD, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (aeval fun l => i (x l)) (S.ω.c a o l) = i (aeval x (S.ω.c a o l)) from
    CharZeroMvPolynomialCondition.aevalIdentity_21 (i.restrictScalars S.k) x _]
  ring

end PrimeCharPCondition_13

namespace PrimeCharPCondition_13

theorem homogeneousEqConst_3 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (f : K₀ →ₐ[S.E] L) (c : S.G.Point S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K₀ c) = S.const L c := by
  unfold UltrafilterTendstoTendstoCharZero.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.hIdentity, e]

theorem valueEqZero_129 (Y : S.G.Point K) (ecInProof_3 : S.StepSubmoduleSystemCondition Y Y) (Z : S.G.Point K₀) (hZImpl : S.GeneratesInProof Z) {c : K₀}
    (hc : ∀ D : Derivation S.E K₀ K₀, LamAlgebraMapCondition S Y D Z → D c = 0) (i : K₀ →ₐ[S.E] K₂) (i' : K →ₐ[S.E] K₂)
    (D : Derivation S.E K₂ K₂)
    (hD : S.homogeneousRestrictScalars D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) =
      S.homogeneousRestrictScalars D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)) : D (i c) = 0 := by
  classical
  obtain ⟨o, ζ, ho, hζ, htop⟩ := hZImpl
  obtain ⟨n, t, ht⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (E := S.E) (C := K₀) (K := K₀) htop
  obtain ⟨bv, hbv⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (E := S.E) (C := K₀) (K := K₀) ht
  obtain ⟨subsetAdjoinInlMem, p, e, lam, -, hNe, hlam⟩ := S.lamIffSubmodule Y
  have he : ∀ j, ∃ D' : Derivation S.E K K, S.homogeneousRestrictScalars D' Y = fun a => algebraMap S.E K (e j a) :=
    fun j => (hNe (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have hLamEqDivLeSelf : ∀ k (w : Fin S.ω.g → S.E),
      (∃ D' : Derivation S.E K K, S.homogeneousRestrictScalars D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, lam k a * w a = 0 := by
    intro k w hw
    have h1 := (hlam S.E w).2 (by simpa using (hNe w).1 hw) k
    simpa [smul_eq_mul] using h1
  have hY' : ∀ mvPolynomialInProof_1020 : Fin S.ω.g → S.E, (∀ w : Fin S.ω.g → S.E,
      (∃ D' : Derivation S.E K K, S.homogeneousRestrictScalars D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, mvPolynomialInProof_1020 a * w a = 0) →
      ∑ a, mvPolynomialInProof_1020 a • S.homogeneousRestrictScalars D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y) a = 0 := by
    intro mvPolynomialInProof_1020 expInProof_154
    have hmem := (S.derivationIffSubmodule i' (fun _ : Unit => Y)
      (fun _ => S.homogeneousRestrictScalars D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y))).1 ⟨D, fun _ => rfl⟩
    have hmemImpl := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := K₂) (φ := fun _ : Unit => Fin S.ω.g → K₂) ()) hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmemImpl
    refine lamEqZero_3 mvPolynomialInProof_1020 _ (fun D' => ?_) hmemImpl
    simp only [Function.comp_apply, LinearMap.proj_apply]
    rw [show ∑ a, mvPolynomialInProof_1020 a • i' (S.homogeneousRestrictScalars D' Y a) = i' (∑ a, mvPolynomialInProof_1020 a • S.homogeneousRestrictScalars D' Y a) by
      simp [map_sum, map_smul], ecInProof_3 mvPolynomialInProof_1020 expInProof_154 D', map_zero]
  have hZ' : ∀ k, ∑ a, lam k a • S.homogeneousRestrictScalars D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) a = 0 :=
    fun k => by rw [hD]; exact hY' (lam k) (hLamEqDivLeSelf k)
  have hElimGtIdentity : ∀ (β : Fin n → K₀) a, S.homogeneousRestrictScalars (∑ m, β m • bv m) Z a = ∑ m, β m * S.homogeneousRestrictScalars (bv m) Z a := by
    intro β a
    simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars]
    rw [S.G.evalIdentity_11 S.homogeneous a _ hζ ho]
    have hv' : ∀ m, S.G.natDegreeIdentity S.homogeneous a ((bv m).restrictScalars S.k) Z =
        S.ω.value a o ζ ((bv m).restrictScalars S.k) := fun m => S.G.evalIdentity_11 S.homogeneous a _ hζ ho
    simp only [hv', LogForms.value, Derivation.restrictScalars_apply, sumIdentity_9, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  set A : Fin p → Fin n → K₀ := fun k m => ∑ a, lam k a • S.homogeneousRestrictScalars (bv m) Z a
  have mulLeAdd : ∀ β : Fin n → K₀, (∀ k, ∑ m, β m * A k m = 0) → ∑ m, β m * bv m c = 0 := by
    intro β hβ
    have algebraMapInProof_147 : LamAlgebraMapCondition S Y (∑ m, β m • bv m) Z := by
      intro mvPolynomialInProof_1020 expInProof_154
      have hspImpl : S.homogeneousRestrictScalars (∑ m, β m • bv m) Z ∈
          Submodule.span K₀ (Set.range fun j a => algebraMap S.E K₀ (e j a)) := by
        refine (hlam K₀ _).1 fun k => ?_
        rw [← hβ k]
        simp only [hElimGtIdentity, A, Finset.smul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm]
      refine lamEqZero_3 mvPolynomialInProof_1020 _ (fun j => ?_) hspImpl
      rw [show ∑ a, mvPolynomialInProof_1020 a • algebraMap S.E K₀ (e j a) = algebraMap S.E K₀ (∑ a, mvPolynomialInProof_1020 a * e j a) by
        simp [map_sum, Algebra.smul_def], expInProof_154 (e j) (he j), map_zero]
    have h1 := hc _ algebraMapInProof_147
    rwa [sumIdentity_9] at h1
  obtain ⟨ℓ, hℓ⟩ := rangeIdentity_14 A (fun m => bv m c) mulLeAdd
  have hk : ∀ k, ∑ m, D (i (t m)) * i (A k m) = 0 := by
    intro k
    rw [← hZ' k]
    simp only [homogeneousEqSum S i ht (fun m => bv m) hbv D Z, A, map_sum, map_smul, Finset.smul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm]
  rw [regAtIdentity i ht (fun m => bv m) hbv D c]
  calc ∑ m, D (i (t m)) * i (bv m c) = ∑ m, D (i (t m)) * i (∑ k, ℓ k * A k m) :=
        Finset.sum_congr rfl fun m _ => by rw [← hℓ m]
    _ = ∑ k, i (ℓ k) * ∑ m, D (i (t m)) * i (A k m) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    _ = 0 := by simp [hk]

end PrimeCharPCondition_13

variable (S : UltrafilterTendstoTendstoCharZero) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem homogeneousIdentity_2 (Y : S.G.Point K) (hY : S.GeneratesInProof Y) (ecInProof_3 : S.StepSubmoduleSystemCondition Y Y) (S₀ : AddSubgroup (S.G.Point S.E))
    (hRangeIffAeval : S.supportMatrix Y = S₀) (hCardIdentity_4 : NumberFieldCondition S₀) (Z : S.G.Point K₀) (hZImpl : S.GeneratesInProof Z)
    (hLe_130 : S₀ ≤ S.addSubgroupPoint Z) (Ψ : S.G.Point K₀) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K₀} (hy : Ψ.SrcCompatAevalIffTgtData y)
    (hb : y b = 1) (hyDImpl : ∀ D : Derivation S.E K₀ K₀, LamAlgebraMapCondition S Y D Z → ∀ l, D (y l) = 0)
    {s : S.G.Point S.E} (hs : s ∈ S₀) (f : K₀ ≃ₐ[S.E] K₀)
    (hf : S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ := by
  classical
  have hsY : ∀ s' ∈ S₀, s' ∈ S.addSubgroupPoint Y := fun s' hs' => by
    rw [S.supportMatrixIff]
    intro p hp
    rw [hRangeIffAeval] at hp ⊢
    exact S₀.add_mem hp hs'
  obtain ⟨ofRealInProof_10, hArithmeticActionIdentity⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hZImpl
  obtain ⟨hGenerates, inrInProof_39⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hY
  obtain ⟨K₂, _, _, _, _, i, i', hσ⟩ := PrimeCharPCondition_13.existsHaveIIsDomain S.k S.E K₀ K
  set W := S.G.map S.homogeneous (i.restrictScalars S.k) Z - S.G.map S.homogeneous (i'.restrictScalars S.k) Y
    with hW
  obtain ⟨o', w, hwo, hw⟩ := LogForms.Point.existsPointSmul S.homogeneous W
  set F := IntermediateField.adjoin S.E (Set.range w)
  haveI : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap S.E F).injective
  have sizedInProof_31 : ∀ s' (hs' : s' ∈ S₀), ∃ σ : K₂ →ₐ[S.E] K₂,
      (∀ x, σ (i x) = i (ofRealInProof_10 (.ofAdd ⟨s', hLe_130 hs'⟩) x)) ∧ ∀ a ∈ F, σ a = a := by
    intro s' hs'
    obtain ⟨σ, hσi, hOfAddHs⟩ := hσ (ofRealInProof_10 (.ofAdd ⟨s', hLe_130 hs'⟩)) (hGenerates (.ofAdd ⟨s', hsY s' hs'⟩))
    refine ⟨σ, hσi, ?_⟩
    have hLocGt_2 : S.G.map S.homogeneous (σ.restrictScalars S.k) W = W := by
      have e1 : (σ.restrictScalars S.k).comp (i.restrictScalars S.k) = (i.restrictScalars S.k).comp
          (((ofRealInProof_10 (.ofAdd ⟨s', hLe_130 hs'⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
        AlgHom.ext hσi
      have e2 : (σ.restrictScalars S.k).comp (i'.restrictScalars S.k) = (i'.restrictScalars S.k).comp
          (((hGenerates (.ofAdd ⟨s', hsY s' hs'⟩) : K ≃ₐ[S.E] K) : K →ₐ[S.E] K).restrictScalars S.k) :=
        AlgHom.ext hOfAddHs
      rw [hW, map_sub, S.G.hIdentity, S.G.hIdentity, e1, e2, ← S.G.hIdentity, ← S.G.hIdentity, hArithmeticActionIdentity, inrInProof_39, map_add, map_add,
        PrimeCharPCondition_13.homogeneousEqConst_3, PrimeCharPCondition_13.homogeneousEqConst_3]
      abel
    have hfix : ∀ l, σ (w l) = w l := by
      have h1 := S.G.pointGtHIdentityGt S.homogeneous (σ.restrictScalars S.k) hw
      rw [hLocGt_2] at h1
      obtain ⟨u, -, he⟩ := hw.existsAlgebraMapRange h1
      have hu : u = 1 := by
        have := congrFun he o'
        simp only [hwo.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one, AlgHom.restrictScalars_apply] at this
        exact this.symm
      intro l
      have := congrFun he l
      simpa [hu] using this
    intro a ha
    have hle : Algebra.adjoin S.E (Set.range w) ≤ AlgHom.equalizer σ (AlgHom.id S.E K₂) :=
      Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hfix l
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have h₁ : σ a₁ = a₁ := hle ha₁
    have h₂ : σ a₂ = a₂ := hle ha₂
    rw [map_div₀, h₁, h₂]
  have hderiv : ∀ l, ∀ D : Derivation S.E K₂ K₂, (∀ a ∈ F, D a = 0) → D (i (y l)) = 0 := by
    intro l D hDF
    refine PrimeCharPCondition_13.valueEqZero_129 S Y ecInProof_3 Z hZImpl (fun D' hD' => hyDImpl D' hD' l) i i' D ?_
    have hPolynomialGtAlgebraMap : S.homogeneousRestrictScalars D W = 0 := by
      funext a
      simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, Pi.zero_apply]
      rw [S.G.evalIdentity_11 S.homogeneous a _ hw hwo]
      simp only [LogForms.value, Derivation.restrictScalars_apply]
      exact Finset.sum_eq_zero fun l _ => by
        rw [hDF _ (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩), mul_zero]
    have hWY : W + S.G.map S.homogeneous (i'.restrictScalars S.k) Y = S.G.map S.homogeneous (i.restrictScalars S.k) Z :=
      by rw [hW]; exact sub_add_cancel _ _
    have h1 := addIdentity_102 S D W (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)
    rwa [hWY, hPolynomialGtAlgebraMap, zero_add] at h1
  have hOfAddIdentity_2 : ∀ l s' (hs' : s' ∈ S₀), ofRealInProof_10 (.ofAdd ⟨s', hLe_130 hs'⟩) (y l) = y l := by
    intro l
    obtain ⟨μ, hμ, hNormEqLtOfLeOfLt_5⟩ : IsAlgebraic F (i (y l)) :=
      FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (E := F) (K := K₂) fun D =>
        hderiv l (D.restrictScalars S.E) fun a ha => D.map_algebraMap ⟨a, ha⟩
    let τ' : Multiplicative S₀ →* (K₀ ≃ₐ[S.E] K₀) :=
      ofRealInProof_10.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion hLe_130))
    have hroots : {θ : K₂ | Polynomial.aeval θ μ = 0}.Finite := by
      have hm : μ.map (algebraMap F K₂) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F K₂).injective).2 hμ
      refine ((μ.map (algebraMap F K₂)).roots.toFinset.finite_toSet).subset fun θ hθ => ?_
      simp only [Set.mem_setOf_eq] at hθ
      simp [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hθ]
    have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • y l).Finite := by
      refine (hroots.preimage i.injective.injOn).subset ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨σ, hσi, hIntermediateFieldIdentity_2⟩ := sizedInProof_31 _ (Multiplicative.toAdd b).2
      show Polynomial.aeval (i (τ' b • y l)) μ = 0
      have hb : τ' b • y l = ofRealInProof_10 (.ofAdd ⟨_, hLe_130 (Multiplicative.toAdd b).2⟩) (y l) := rfl
      let hAlgebraicEquiv : K₂ →ₐ[F] K₂ := { σ.toRingHom with commutes' := fun a => hIntermediateFieldIdentity_2 a a.2 }
      have rangeConsConsEmpty : σ (i (y l)) = hAlgebraicEquiv (i (y l)) := rfl
      rw [hb, ← hσi, rangeConsConsEmpty, Polynomial.aeval_algHom_apply, hNormEqLtOfLeOfLt_5, map_zero]
    intro s' hs'
    exact NumberFieldCondition.withZeroMulIntIdentity hCardIdentity_4 τ' hfin (.ofAdd ⟨s', hs'⟩)
  have hfτ : (f : K₀ →ₐ[S.E] K₀) = (ofRealInProof_10 (.ofAdd ⟨s, hLe_130 hs⟩) : K₀ →ₐ[S.E] K₀) :=
    UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.GeneratesInProof.fEqG_9 S hZImpl (by rw [hf, hArithmeticActionIdentity])
  have hfy : (fun l => ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (y l)) = y := by
    funext l
    rw [AlgHom.restrictScalars_apply, hfτ]
    exact hOfAddIdentity_2 l s hs
  have h1 := S.G.pointGtHIdentityGt S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) hy
  rw [hfy] at h1
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext h1 hy

end Corollaries.LogCotangent.ArithmeticCondition_23
