import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.AnalyticCones.FinInf
import P.EffectiveAbelianVarieties.AnalyticCones.LinearAlgebraLemmas
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ProdIdentity
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.InjectiveRingHom
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExpLtMatrix
import P.EffectiveAbelianVarieties.ComplexTori.ExistsIsAlgebraic

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem existsNumberField_3 {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ EncArrTopEncData A e} (t : subringInProof_7 A Ω j)
    (hε : ∀ t, e (ε t) = ex t) : ∃ (M : snocLast) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _),
      KerIsOfFinAddOrderRangeKerData A X π ∧ X.Ω = Ω ∧ ∀ a, Pt.map A e rfl (π a) = j (existsEncArr a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AllData.Pt.map A (i := algebraMap K AlgebraicNumbers) e rfl
  have inj : Function.Injective io := AllData.injectiveInProof_3 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : EncArrTopEncData A e} (q : n • y = 0) : ∃ P, io P = y :=
    AllData.pIdentity_3 (AllData.isAlgebraicAlgebraicNumbers finInf) rfl z q
  have tor : ∀ {n} {a : ZmultiplesCarrier (Fin g)}, n • a ∈ submoduleInProof_19 _ → (m * n) • j (existsEncArr a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (addSubgroupIffSubmodule_2.2 ha)
  choose π₀ hπ using fun a : ZmultiplesCarrier (Fin g) => show ∃ y, io y = j (addMonoidHomMk g a) by
    obtain ⟨n, n0, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (existsEncArr a) := hπ
  have fx (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ (EncArrTopEncData A e) :=
    { toFun σ := (cjImpl A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AllData.Pt.ext (by
        change AllData.specMapImpl (RingHom.id ℂ) ≫ P.xIdentity_2 = _
        simp [AllData.specMapImpl])
      map_mul' σ τ := LinearMap.ext fun P => AllData.Pt.ext (by
        change AllData.specMapImpl ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.xIdentity_2 =
          AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ AllData.specMapImpl (τ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2
        simp [AllData.specMapImpl]) }
  have existsCastSubmatrix (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) (ν : DualCondition K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AllData.Pt.ext (by
    change AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ AllData.specMapImpl e ≫ _ =
      AllData.specMapImpl e ≫ AllData.specMapImpl (ν.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, AllData.MvPolynomialAlgebraicNumbers.specMapIdentity_2, AllData.MvPolynomialAlgebraicNumbers.specMapIdentity_2]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, minpolyIdentity, lc, hΦ⟩ := J.ValuationMvPolynomialCondition.prodIdentity_3 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.gEqInl _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := AllData.expLtMatrix P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := existsIsAlgClosureAlgebraicNumbers e (fx σ)
      rw [existsCastSubmatrix σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.FinrankIdentityCondition_2 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((minpolyIdentity.ex r).trans (hε r).symm)
  have overSpec (γ : DualCondition M) (σ : DualCondition K) (q : σ.1 = γ.1) (a a' : ZmultiplesCarrier (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := existsRingAut_2 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, existsCastSubmatrix _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := conclusionInProof_4 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.injectiveRingHom_2 minpolyIdentity c0 lc ⟨max m' (max m 2), ?_⟩, minpolyIdentity⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, overSpec, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, l2Impl⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine overSpec γ (finrankBound le γ) rfl a a (AllData.Pt.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ l2Impl (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg AllData.Pt.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact addSubgroupIffSubmodule.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, inlInr_2, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.gEqInl (io y)
    obtain ⟨a, rfl⟩ := xIdentity_17 inlInr_2.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem inlEqFromCols (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    mapsToIdentity Ω (weierstrassPIdentity (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j => (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, ThetaCharacteristics.K.mapsToIdentity]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem inlInrDet {σ : K →+* ℂ} {U} {t : Fin g → _} {u : _ →+ Pt A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : AllData.dim A = g) (x : OpensSurjSurjectiveData (U := U) t u) (s : subringMvPolynomial Ω) (inlInr_2 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : snocLast) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), KerIsOfFinAddOrderRangeKerData A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K AlgebraicNumbers) = σ ∧ ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => xMemRange e (x := ex t)
    (let _ := e.toAlgebra; (SpanBoundArithmeticActionCondition.isAlgebraicInProof_12 t).tower_top AlgebraicNumbers)
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  let j : V (Fin g) →+ EncArrTopEncData A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ mapsToIdentity Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ addSubgroupInProof g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := addSubgroupIff.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← inlEqFromCols]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := existsNumberField_3 (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← inlEqFromCols, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, inlInr_2, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => AllData.injectiveInProof_3 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (addSubgroupIffSubmodule.2 z)]

end ThetaConstants.repEqZero

end
