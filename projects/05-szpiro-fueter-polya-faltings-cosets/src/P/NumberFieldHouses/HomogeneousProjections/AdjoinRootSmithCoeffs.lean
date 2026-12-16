import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition

noncomputable section
namespace Arithmetic.D
open Polynomial

section Charpoly
variable {K : Type*} [Field K]

lemma powIdentity_1109 {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] V} {g : W →ₗ[K] W} {π : V →ₗ[K] W} (h : π ∘ₗ f = g ∘ₗ π) (k : ℕ) :
    π ∘ₗ (f ^ k) = (g ^ k) ∘ₗ π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext v
    have e1 := LinearMap.congr_fun ih (f v)
    have e2 := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply] at e1 e2 ⊢
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, e1, e2]

lemma maxGenEigenspaceEqLinearMap {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (μ : K) (k : ℕ) (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  apply le_antisymm
  · rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
    intro v hvImpl
    rw [LinearMap.mem_ker] at hvImpl ⊢
    rw [← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, hvImpl, map_zero]
  · intro v hvImpl
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, hvImpl⟩

lemma finrankIdentity_63 {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

theorem charpolyDivisibility_2 [IsAlgClosed K] {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (h : π ∘ₗ f = g ∘ₗ π) : g.charpoly ∣ f.charpoly := by
  classical
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (LinearMap.charpoly_monic g).ne_zero ?_
  rw [Multiset.le_iff_count]
  intro μ
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  set k := f.maxGenEigenspaceIndex μ + g.maxGenEigenspaceIndex μ
  rw [maxGenEigenspaceEqLinearMap f μ k (Nat.le_add_right _ _),
    maxGenEigenspaceEqLinearMap g μ k (Nat.le_add_left _ _),
    finrankIdentity_63, finrankIdentity_63]
  have h1 : π ∘ₗ (f - μ • 1) = (g - μ • 1) ∘ₗ π := by
    ext v
    have e := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply] at e
    simp [e]
  have hc := powIdentity_1109 h1 k
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := (LinearMap.range ((f - μ • 1) ^ k)).mapQ (LinearMap.range ((g - μ • 1) ^ k)) π ?_) ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨π v, ?_⟩
    have e := LinearMap.congr_fun hc v
    simp only [LinearMap.comp_apply] at e
    exact e.symm
  · intro w
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

def endInProof_9 (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V] :
    Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

lemma arithmeticEq_28 {V : Type*} [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V] (v : V) :
    endInProof_9 K V v = (X : K[X]) • v := rfl

lemma charpolyIdentity_4 {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V] [IsScalarTower K K[X] V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W] [Module K W] [IsScalarTower K K[X] W]
    [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) : (endInProof_9 K W).charpoly = (endInProof_9 K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (endInProof_9 K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, arithmeticEq_28]

lemma idealEqLeadingCoeff (d : K[X]) (hd : d ≠ 0) [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (endInProof_9 K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : endInProof_9 K (K[X] ⧸ Ideal.span {d}) = Algebra.lmul K (AdjoinRoot d) (AdjoinRoot.root d) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    show (X : K[X]) • Ideal.Quotient.mk (Ideal.span {d}) q =
      Ideal.Quotient.mk (Ideal.span {d}) X * Ideal.Quotient.mk (Ideal.span {d}) q
    rw [← map_mul]
    rfl
  have hc := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hd, Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix] at hc
  rw [hT]
  exact hc

lemma idealEqLeadingCoeff_2 (n : ℕ) (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (endInProof_9 K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly = ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [charpolyIdentity_4 (Fin.consLinearEquiv K[X] (fun i => K[X] ⧸ Ideal.span {d i}))]
    have hprodImpl : endInProof_9 K ((K[X] ⧸ Ideal.span {d 0}) × ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (endInProof_9 K _).prodMap (endInProof_9 K _) := LinearMap.ext fun _ => rfl
    rw [hprodImpl, LinearMap.charpoly_prodMap, idealEqLeadingCoeff _ (hd 0),
      ih (fun i => d i.succ) (fun i => hd i.succ), Fin.prod_univ_succ]

lemma associatedIdeal {R S : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] {n : ℕ} (b : Module.Basis (Fin n) R S) {x : S} (hx : x ≠ 0)
    (hI : Ideal.span {x} ≠ ⊥) :
    Associated (∏ i, Ideal.smithCoeffs b (Ideal.span {x}) hI i) (Algebra.norm R x) := by
  classical
  set I := Ideal.span {x}
  let normLeC := I.ringBasis b hI
  let constantCoeffEqAdd := I.selfBasis b hI
  let φ : S →ₗ[R] I :=
    { toFun := fun s => ⟨x * s, I.mul_mem_right s (Ideal.mem_span_singleton_self x)⟩
      map_add' := fun s t => Subtype.ext (mul_add x s t)
      map_smul' := fun r s => Subtype.ext (mul_smul_comm r x s) }
  let ι : I →ₗ[R] S :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Bijective φ := by
    refine ⟨fun s t hst => mul_left_cancel₀ hx (congrArg Subtype.val hst), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, Subtype.ext (mul_comm x a)⟩
  let ψ := LinearEquiv.ofBijective φ hφ
  have hLogMulIdentity : Algebra.lmul R S x = ι ∘ₗ φ := LinearMap.ext fun _ => rfl
  have hdiag : LinearMap.toMatrix constantCoeffEqAdd normLeC ι = Matrix.diagonal fun i => Ideal.smithCoeffs b I hI i := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change normLeC.repr (constantCoeffEqAdd j : S) i = _
    rw [Ideal.selfBasis_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  have hunit := LinearEquiv.isUnit_det ψ normLeC constantCoeffEqAdd
  refine ⟨hunit.unit, ?_⟩
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix normLeC, hLogMulIdentity, LinearMap.toMatrix_comp normLeC constantCoeffEqAdd normLeC, Matrix.det_mul,
    hdiag, Matrix.det_diagonal, IsUnit.unit_spec]
  rfl

lemma existsIdealSpan_4 {S : Type*} [CommRing S] [IsDomain S] [Algebra K[X] S]
    [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ} (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (endInProof_9 K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  set d := Ideal.smithCoeffs b (Ideal.span {x}) hI
  have hd : ∀ i, d i ≠ 0 := Ideal.smithCoeffs_ne_zero b _ hI
  have : ∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i}) := fun i => (AdjoinRoot.powerBasis (hd i)).finite
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have hfin : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨hfin, ?_⟩
  rw [← charpolyIdentity_4 e, idealEqLeadingCoeff_2 n d hd]
  refine Associated.trans ?_ (associatedIdeal b hx hI)
  refine Associated.prod _ _ _ fun i _ => associated_mul_unit_left (d i) _ ?_
  exact isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hd i))).isUnit

lemma charpolyDivisibility [IsAlgClosed K] {S : Type*} [CommRing S] [Algebra K[X] S] [Algebra K S]
    [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J) [Module.Finite K (S ⧸ I)]
    [Module.Finite K (S ⧸ J)] : (endInProof_9 K (S ⧸ J)).charpoly ∣ (endInProof_9 K (S ⧸ I)).charpoly := by
  refine charpolyDivisibility_2 _ _ ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K) ?_ ?_
  · intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk I s, rfl⟩
  · exact LinearMap.ext fun v => map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v

lemma ofSurjectiveIdeal {S : Type*} [CommRing S] [Algebra K S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] : Module.Finite K (S ⧸ J) := by
  refine Module.Finite.of_surjective (Ideal.Quotient.factorₐ K hIJ).toLinearMap fun z => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk I s, rfl⟩

end Charpoly

theorem cardBound_35 : IsAlgClosedPrimeCondition := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.vanishingIdealEqIdeal
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let bAImpl := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis bAImpl
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis bAImpl
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with hxdef
  set y : AdjoinRoot G := AdjoinRoot.mk G (vandermondeGtDet G ^ p) with hydef
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * vandermondeGtDet G) ^ p) with starInProof_8
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * vandermondeGtDet G)) with depInProof_147
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [starInProof_8, hxdef, hydef, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hδ : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos hA.a1 (by have := hA.N2; omega)) (by have := hA.N2; omega)
  have hValueNonneg_26 : Δ ≠ 0 := by
    intro h
    have := hA.hNatDegreeEqMul
    rw [h, natDegree_zero] at this
    omega
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    rw [hA.hNatDegreeEqMul] at this
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hxdef, map_pow, map_pow, ← hA.norm]
  have hLe_49 : Algebra.norm K[X] w = Φ ^ p := by rw [starInProof_8, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ hValueNonneg_26 hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hLe_49
    exact pow_ne_zero _ mvPowerSeriesConstantCoeff_4 hLe_49.symm
  obtain ⟨hfx, hAlgebraMapIdentity_29⟩ := existsIdealSpan_4 (K := K) bAImpl hx0
  obtain ⟨hfw, hPtsEqSelfOfNhds⟩ := existsIdealSpan_4 (K := K) bAImpl hw0
  set J := Ideal.span {x, w} with hJdef
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have hwJ : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := ofSurjectiveIdeal hxJ
  have hAdjoinRootIdentity_3 : (endInProof_9 K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (charpolyDivisibility hxJ).trans (hnx ▸ hAlgebraMapIdentity_29.dvd)
  have hAdjoinRootIdentity_6 : (endInProof_9 K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (charpolyDivisibility hwJ).trans (hLe_49 ▸ hPtsEqSelfOfNhds.dvd)
  set γ := gcd Δ Φ with gcdInProof_6
  have hValueNonneg_24 : γ ≠ 0 := fun h => hValueNonneg_26 ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd mvPowerSeriesConstantCoeff_4
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have hNatAbsIdentity : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' hValueNonneg_24 (gcd_dvd_left Δ Φ)).symm
  have hEuclideanDomainIdentity : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' hValueNonneg_24 (gcd_dvd_right Δ Φ)).symm
  have hkeyImpl : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [hNatAbsIdentity, hEuclideanDomainIdentity]
    linear_combination (-(γ ^ p)) * hαβ
  have hAdjoinRootIdentity_5 : (endInProof_9 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    hkeyImpl ▸ dvd_add (dvd_mul_of_dvd_right hAdjoinRootIdentity_3 α) (dvd_mul_of_dvd_right hAdjoinRootIdentity_6 β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (endInProof_9 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd hAdjoinRootIdentity_5 (pow_ne_zero _ hValueNonneg_24)
  have hNatDegreeEqBy_9 : γ.natDegree + 2 * N < Δ.natDegree := by
    rw [hA.hNatDegreeEqMul]
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (endInProof_9 K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hAlgebraMapIdentity_29)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with hLdef
  let toOverBaseChange : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have hkerImpl : J.restrictScalars K ≤ LinearMap.ker toOverBaseChange := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ toOverBaseChange hkerImpl ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hLinearMapIdentity := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (2 * N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end Arithmetic.D
