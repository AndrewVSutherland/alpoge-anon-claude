import P.MumfordTateHeights.SymplecticBlockEmbeddings.InlInr

set_option autoImplicit false
open PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory (submoduleInProof_35 inlInr_2 adjoinMembership mulLePow_21 powBoundInProof_201 mvPolynomialGt_2 mvPolynomialGt)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinearImpl R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.subgroupInProof_12
open Matrix BinaryPolynomialImpl
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2 SubringIsHomogeneousOneData)
variable {g l : ℕ} [Fact l.Prime]
theorem submoduleInProof_507 (l1 : SiegelModularVarieties.coefficientNormImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (r1 : SubfieldSubringCondition_2) (D : Dt) {g : ℕ} (io : Fintype.card (idealMvPowerSeries_2 g) ≤ R₀) :
    submoduleInProof_35 9 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_7 D g) := ⟨(Fintype.card (idealMvPowerSeries_2 g)).factorial, (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y U ρ τ i u M M0 => by
  clear io
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, inlInr_2, o⟩ := logHeightBound u.re.1.1.2.1 ((dimInProof_2 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (idealMvPowerSeries_2 g)).factorial_pos
  generalize (Fintype.card (idealMvPowerSeries_2 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (subgroupInProof_8 U ρ i m l), (N : ℚ_[l]) • x ∈ subringMatrix_5 l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (subgroupInProof_8 U ρ i m l ∪ subfieldInProof (subgroupInProof_8 U ρ i m l)), logDetEqMax s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := existsMatrix_9 (Algebra.adjoin ℚ_[l] (subgroupInProof_8 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd inlInr_2.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := subInProof_13.optionEquivLeftEqZero ⟨e, by rw [z.valuationLtIsAlgebraic m l m0]; exact ⟨_, _, d.toAffinePoint⟩, s, fun x h => by
      have := powIdentity_38 (padicIntMembership c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', z1Impl, z2Impl, powMemAddSubmonoid⟩ := mulEqPrime (fun l _ => Submonoid.closure (subgroupInProof_8 U ρ i m l ∪ {x ∈ subfieldInProof (subgroupInProof_8 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) inlInr_2) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact powIdentity_38 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact powIdentity_38 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := matrixMembership_6 z1Impl z2Impl
  have c := (l1 g).1 τ u.re.2.1
  have p : PrImpl y U ρ i (J (Fin g) ℚ) (SiegelModularVarieties.ofRealIdentity τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [idealSpanIdentity_8]; exact c.2.2.1, fun x h => (tendstoGtAtTop D g U ρ y τ u.re x h).2⟩, u.un, u.ofRealIdentity⟩
  obtain ⟨τ', -, u'⟩ := p.subfieldIdentity_3 E
  have q : ∀ (l : ℕ) [Fact l.Prime], subgroupInProof_8 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' subgroupInProof_8 U ρ i m l :=
    fun l _ => matrixIdentity_411 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ subgroupInProof_8 U ρ i m l, ringHomEqSupport x = -x := fun l _ x h =>
    iffMulNegEqNegOfAddEqZeroLeft.1 (matrixInProof_428 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := powMemAddSubmonoid l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← ringHomEqSupport, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := xIdentity_116 _ (E.inj _) h
    exact e _ _ x (powMemAddSubmonoid l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (powMemAddSubmonoid l _ (Submonoid.subset_closure (.inr ⟨subfieldMembership_7 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (idealSpan_2 ℂ A) (by rw [← E.map]; exact n))⟩
end PureShimura.SymplecticEmbeddings.subgroupInProof_12
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix BinaryPolynomialImpl Polynomial
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {c c₁ c₂ c₃ : numberFieldHeight y U ρ i}
theorem submoduleInProof_578 (relativeInequalityAtMono : IsOfFinOrderExpCondition) (D : Dt) {g : ℕ} (io : Fintype.card (idealMvPowerSeries_2 g) ≤ R₀) : submoduleInProof_35 8 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_6 D g) :=
  ⟨((Fintype.card (idealMvPowerSeries_2 g) + 1) ^ Fintype.card (idealMvPowerSeries_2 g) ^ 2) ^ Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) + 1, by
    rw [Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y U ρ τ i h z => by
  choose α hα using subgroupEquiv_2 relativeInequalityAtMono h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((subalgebraInProof_20 U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (subalgebraInProof_20 U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : subalgebraInProof_20 U ρ i}, x ∈ Subalgebra.center ℚ (subalgebraInProof_20 U ρ i) ↔ ∀ a ∈ subalgebraInProof_20 U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := xEqY_40 (submonoidEndCard fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => injectiveInProof_29 (T := fun x : subalgebraInProof_20 U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (aevalIdentity_13 (S := (fun x => matrixInProof_10 ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (idealMvPowerSeries_2 g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (matrixInProof_10 ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff matrixIdentity_52] at n
        exact congrArg _ (sub_eq_zero.1 (d.mulEqZero (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((matrixInProof_10 ℂ).toRatAlgHom.comp (subalgebraInProof_20 U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => matrixInProof_10 ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (matrixIdentity_52 e))
  have mem := fun c (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (subalgebraInProof_20 U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (subalgebraInProof_20 U ρ i).toSubmodule)
    ((subalgebraInProof_20 U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : subalgebraInProof_20 U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, n2Impl⟩ := d.isUnitEqMul F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (iffDerivationCastMatrix _ _ _ _ _).2 (mulIdentity_444 n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (iffDerivationCastMatrix _ _ _ _ _).2 ((n2Impl _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix BinaryPolynomialImpl Polynomial
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {c c₁ c₂ c₃ : numberFieldHeight y U ρ i}
theorem submoduleFactorialBound (l1 : SiegelModularVarieties.coefficientNormImpl) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (r1 : SubfieldSubringCondition_2) (relativeInequalityAtMono : IsOfFinOrderExpCondition) (D : Dt) {g : ℕ} (io : Fintype.card (idealMvPowerSeries_2 g) ≤ R₀) :
    submoduleInProof_35 9 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_4 D g) := by
  classical
  obtain ⟨a, a₀, h1⟩ := submoduleInProof_578 B₀ relativeInequalityAtMono D io
  refine ⟨a * ((2 + 1) ^ Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1), (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (idealMvPowerSeries_2 g) ^ 2 + 1)) (R := fun c₁ c₂ : numberFieldHeight y U ρ i => ∀ φ, subalgebraInProof_22 c₁ c₂ φ →
      matrixInProof_10 ℝ φ * ofRealIdentity c₁.τ = ofRealIdentity c₂.τ * matrixInProof_10 ℝ φ) equivalenceGtSubalgebra fun o => by
    let T := fun j : matrixSymplecticGroup g ℝ => j * j = -1 ∧ subalgebraInProof_22 o o (j - ofRealIdentity o.τ) ∧
      ∀ b ∈ rulesImpl U ρ i, matrixInProof_10 ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * matrixInProof_10 ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using subalgebraInProof_22.ofRealIdentity_6 z (subfieldInProof_2.iMemRules h) ((submoduleInProof_59 o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := xEqY_40 (injectiveInProof_29 (T := T) (aevalIdentity_13 (S := matrixInProof_178 '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) matrixInProof_178) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff injectiveMatrix_17] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) matrixInProof_178 (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => injectiveMatrix_17 e)
    choose! u hu using fun c (p : ∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 o c φ.1) => show ∃ u : (matrixSymplecticGroup g ℝ)ˣ, subalgebraInProof_22 o c u.1 from
      p.elim fun φ p => ⟨Units.map (matrixInProof_10 (ι := idealMvPowerSeries_2 g) ℝ).toMonoidHom φ, p.matrixInProof_10 ℝ⟩
    have t : ∀ c, (∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 o c φ.1) → T ((u c)⁻¹.1 * ofRealIdentity c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).fderivIdentity.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨submoduleLeP_2.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (ofRealIdentity _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := submoduleLeP_2.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (tendstoGtAtTop _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.wMembership c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (tendstoGtAtTop _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (matrixInProof_30 _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * ofRealIdentity c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := subalgebraInProof_22.ofRealIdentity_6 z (subfieldInProof_2.iMemRules h) (((hu _ q).fderivIdentity.mul (s.matrixInProof_10 ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (iffDerivationCastMatrix (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.CastNeOneIsOpenSphereTheory
open Matrix BinaryPolynomialImpl Topology
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ} {c₁ c₂ c₃ : numberFieldHeight y U ρ i}
variable {l m : ℕ} [Fact l.Prime] {n n' χ : matrixSymplecticGroup g ℚ_[l]}
variable (u : subfieldInProof_2 y U ρ τ i) (z : subringInProof_27 U ρ τ i) (m0 : 0 < m)
include u
include z m0
omit u z m0 in
theorem sepResMap (algebraMapEqSingle : SubfieldSubringCondition_2) (existsMvPolynomialTotalDegree : IsIntegralComapCondition) (mvPolynomialIffValuation : ValuationSubringComapCondition) (D : Dt) {g : ℕ} (io : Fintype.card (idealMvPowerSeries_2 g) ≤ R₀) : submoduleInProof_35 9 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_5 D g) :=
  ⟨Fintype.card (Fin (Fintype.card (idealMvPowerSeries_2 g)) → Fin (Fintype.card (idealMvPowerSeries_2 g) + 1)) + Fintype.card (idealMvPowerSeries_2 g), by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y U ρ τ i m M G l _ valueEqZero_22 => by
  have u := G.un
  have z := (algebraMapEqSingle D g).choose_spec y U ρ τ i u
  have e := z.valuationLtIsAlgebraic m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := existsMatrix_9 (Algebra.adjoin ℚ_[l] (subgroupInProof_8 U ρ i m l))
  have L : subInProof_13 (subgroupInProof_8 U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.toAffinePoint⟩, 0, fun o k =>
    mvPolynomialIdentity_87.2 ((Submonoid.closure_le (S := (subringMatrix_5 l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r addBound_2 c₁ c₂ T φ ⟨χ, a, b, b'⟩ mvPolynomialInProof_7 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.idealInclusion
    let S : Setoid (numberFieldHeight y U ρ i) := ⟨fun c c' => ∃ χ : (matrixSymplecticGroup g ℚ_[l])ˣ, subalgebraInProof_22 c c' χ.1, fun _ => ⟨1, subalgebraInProof_127⟩, fun ⟨_, h⟩ => ⟨_, subalgebraInProof_49 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, subalgebraInProof_34 h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (matrixInProof_10 ℚ_[l]).toMonoidHom φ, subalgebraMatrix_8 k⟩] at h₁ h
    obtain ⟨a, measureInProof_2, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (dNotMemAdjoin u z G.pos (hχ c₂)) (dNotMemAdjoin u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.supportLeLog l valueEqZero_22 k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.supportLeLog l valueEqZero_22 k₂)) (c₂.int l).1.2⟩
    convert subalgebraInProof_34 (subalgebraInProof_34 (subalgebraInProof_49 h₁) (hχ c₂)) (up ((subalgebraMatrixIff (c₁ := c₂) u z G.pos).1 measureInProof_2)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have valuationBound := (subalgebraMatrixIff u z G.pos).2 (totalDegreeIffEval (subalgebraInProof_34 (subalgebraMatrix_8 pr.1) (subalgebraInProof_49 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.evalIdentity_3 (G.supportLeLog l valueEqZero_22) valuationBound (fun v mv lieLeNorm => by
    have := continuousLinearMapProj pr (subalgebraInProof_34 (subalgebraInProof_49 a) (up ((subalgebraMatrixIff (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem lieLeNorm (c₁.int l).1.2)) b') (mvPolynomialInProof_7.zModIff _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at valuationBound n ⊢
    obtain ⟨P⟩ := (mvPolynomialIffValuation l).1
    have c : Continuous fun x : matrixSymplecticGroup g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := matrixMemO (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := subalgebraMatrixMembership (e ▸ valuationBound) f
    have m₁ := e ▸ matrixMemSubalgebraMatrix (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.existsMvPolynomialTotalDegree (G.supportLeLog l valueEqZero_22) P j m₁ n₀ fun a k a0 => by
      rw [show (matrixInProof_10 ℚ_[l] (x.map f)).map P.j = matrixInProof_10 ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine existsMvPolynomialTotalDegree r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (addBound_2 _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := cardEqDet (I.pm j)
    refine ⟨t, (q t _ valuationBound.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (idealMvPowerSeries_2 g))
    (Fintype.card (Fin (Fintype.card (idealMvPowerSeries_2 g)) → Fin (Fintype.card (idealMvPowerSeries_2 g) + 1))))
  convert powIdentity_38 (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [matrixIdentity_83, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩
end PureShimura.SymplecticEmbeddings.CastNeOneIsOpenSphereTheory
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.MvPolynomialTotalDegreeCondition_6
open Matrix PureShimura.L BinaryPolynomialImpl
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}
theorem posGramMap (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (l1 : SiegelModularVarieties.coefficientNormImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (r1 : SubfieldSubringCondition_2) (D : Dt) {g : ℕ}
    (io : Fintype.card (idealMvPowerSeries_2 g) ≤ R₀) (n₀ : D.n ≤ R₀) (k₀ : (isKillingDistinct D.L ℤ).det.natAbs ≤ R₀) : submoduleInProof_35 20 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_3 D g) := by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨mvPolynomialBound D.n (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + Fintype.card (idealMvPowerSeries_2 g) ^ 2 * (Fintype.card (idealMvPowerSeries_2 g)).factorial + 2 +
    (isKillingDistinct D.L ℤ).det.natAbs, by
      rw [mvPolynomialBound, isPrincipalInProof, isPrincipalInProof, Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y U ρ τ i m M N h totalDegreeIffEval c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ subringInProof_37 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    subringMembership_30 fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @mulMemOfReal (idealMvPowerSeries_2 g) _ _ D y U (subringInProof_37 l) (fun c => GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 a2) addBound_3 dimInProof_2 h.un.re.1 N totalDegreeIffEval (subringMembership_30 fun d => n (d.mul_left _))
    (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.detIdentity_3 (u _ (le_add_left le_rfl))) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (submoduleSubsetSpan l1 tendstoGtAtTop h nm) (submoduleSubsetSpan l1 tendstoGtAtTop h nm)
  obtain ⟨π, q⟩ := hf (matrixInProof_12 l1 tendstoGtAtTop h nm c₁) (matrixInProof_12 l1 tendstoGtAtTop h nm c₂)
  obtain ⟨b, b', d, bi⟩ := fieldIdentity (Γ := subringInProof_37 l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).powBoundInProof_14 p
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := sumEqOne_4 d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := q T
  obtain ⟨f1, f2, f3Impl⟩ := eNNRealLeBall d w2Impl submoduleExpSym submoduleInProof_20 c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => f3Impl _ _ (q2Impl x e) (fun a o => mvPolynomialNeAeval c₁ o e) fun a o => mvPolynomialNeAeval c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (q3Impl ψ k.1)⟩, ?_⟩
  have t : T ∈ (subringInProof_37 l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (subringInProof_37 l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (subringInProof_37 l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (elimInProof_5 c₂ (d.m' j).1 (bi j).1) (q1Impl t))
      (elimInProof_5 c₁ (Subalgebra.mul_mem _ (d.m' j).2 w2Impl) (Subring.mul_mem _ (bi j).2 w1Impl))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this
end PureShimura.SymplecticEmbeddings.MvPolynomialTotalDegreeCondition_6
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix BinaryPolynomialImpl Polynomial
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {c c₁ c₂ c₃ : numberFieldHeight y U ρ i}
theorem submoduleInProof_379 (l1 : SiegelModularVarieties.coefficientNormImpl) (elimMono : CoreConditionSubmoduleCondition) (r1 : SubfieldSubringCondition_2) (primrecGtUnpair : SubfieldCardCondition) {S : EvenAevalIdentityValuationData} {D : Dt} {g G : ℕ} (hG : 4 * Fintype.card (idealMvPowerSeries_2 g) = G) (g₀ : G ≤ R₀)
    (existsCastSubmatrix : inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_7 D g)) (gp : inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_3 D G)) (is : inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_4 D G)) (bp : inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_5 D G))
    (cjImpl : inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleIdeal S D G)) (addBound_2 : inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.SubmoduleSubsemiringDepCondition G)) (fl : inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleElim_3 G)) : submoduleInProof_35 20 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime S D g) := by
  classical
  obtain ⟨m, m₀, existsCastSubmatrix⟩ := existsCastSubmatrix
  dsimp only [PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleBinaryPolynomial_7, PureShimuraBounds.ValInvImpTheory.valuationLePow] at existsCastSubmatrix
  rw [hG] at existsCastSubmatrix
  clear hG
  obtain ⟨a, a₀, gp⟩ := gp
  obtain ⟨b, b₀, is⟩ := is
  obtain ⟨c, c₀, bp⟩ := bp
  obtain ⟨d, d₀, cjImpl⟩ := cjImpl
  obtain ⟨e, e₀, addBound_2⟩ := addBound_2
  obtain ⟨f, f₀, fl⟩ := fl
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), by rw [hC]; exact (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y k U N ρ τ i r hk un cr totalDegreeIffEval => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := existsCastSubmatrix y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) totalDegreeIffEval.1
  obtain ⟨ρ, τ, i, h, hMulIdentity_75⟩ := existsCastSubmatrix y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, k1Impl, k2Impl, k3, cjImpl⟩ := cjImpl y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, q1Impl, q2Impl⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk q2Impl
  obtain ⟨T, t1, t2⟩ := logLeFinrank (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : SiegelModularVarieties.submoduleAddSubmonoid G, SiegelModularVarieties.arithmeticActionImpl γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (addBound_2 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, hDivisors⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨submoduleInProof_59 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, hDivisors, fun T sqrtInProof_5 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h totalDegreeIffEval c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 q1Impl) T sqrtInProof_5
          refine ⟨φ, p.1, numCoeIntNumOfDenEqOne fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((primrecGtUnpair D G).choose_spec y U ρ τ i h.un r (hMulIdentity_75 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) sqrtInProof_5 p) fun v => ?_, fun ψ v => p.2 _ (subalgebraInProof_22.ringHomEqSupport z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h totalDegreeIffEval c₁ c₂ l v T sqrtInProof_5
          have o : subalgebraInProof_22 c₁ c₂ (φ - φ') := (submoduleInProof_59 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (matrixIdentity_52 ((valueEqZero_397 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (matrixIdentity_244 l1 c₁.re.2.1 c₂.re.2.1 (hDivisors _ o)) (by
              rw [← matrixIdentity_181, ← map_mul, matrixEqTrace_3, mul_sub, trace_sub, p.2 _ (o.ringHomEqSupport z), p'.2 _ (o.ringHomEqSupport z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), matrixIdentity_83, Rat.cast_natCast]
          exact powIdentity_38 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := fl k₁ τ T k2Impl fun σ s => by
    obtain ⟨x, v, w⟩ := cjImpl σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, k1Impl.trans j1Impl, j2Impl, hValuationSubringGtPowerSeries.trans ?_, fun x p => ?_,
    fun σ u s w => (hPowerSeriesGt σ s).imp fun v p => ⟨p.1, p.2, elimMono S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (numCoeIntNumOfDenEqOne fun l _ => ?_).ex
    rw [matrixIdentity_83, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact powIdentity_38 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [zeroLocusGt, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (matrixEqCast ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' totalDegreeIffEval.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
end PureShimura.SymplecticEmbeddings
end
end
