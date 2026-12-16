import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ExplicitInequalities
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TopEqMatrix
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ValueEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (subgroupInProof Sc subgroupBound existsSubgroupIsUnit existsSubgroupIsUnit_4)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing MvPolynomial
theorem _root_.PureShimuraBounds.subalgebraInProof_2.existsSubgroupMvPolynomial {n l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinearImpl R₀) (sz : Sc R₀ H.L) : ∃ c ≤ subgroupInProof R₀ 5, 0 < c ∧ ∀ _ : LtImpl l,
    ∃ 𝒬 : Finset (MvPolynomial (Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 3) ∧ ∀ (k : Type) [Field k], SubringLamCondition c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : MatrixMvPolynomialCondition _ k,
    AddSubgroupIsOpenDifferentiableOn H y → AddSubgroupIsOpenDifferentiableOn H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y := by
  have hT := subgroupBound hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := existsSubgroupIsUnit_4 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := existsSubgroupIsUnit σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : MatrixMvPolynomialCondition n k, ∃ t, InlCondition H y t := fun k _ _ u y =>
    let ⟨γ, δ, coeffIffRange⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.submoduleMembership_42 δ (coeffIffRange ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hValuePos_30 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom hValuePos_30.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((ringHomMapMulVecEq_2 _ _ _).trans (ht.toPIdentity hValuePos_30 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := ringHomMapMulVecEq_2 (integralClosure A K).val.toRingHom (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact singleIdentity_61 j t ▸ e ▸ ht.int _ hValuePos_30.toTwoFamGenSymData b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : MatrixMvPolynomialCondition n k) s, InlCondition H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, b1Impl, b2Impl⟩ := lamEqResidue (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := algebraMapEqF_2 (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (b1Impl _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using b2Impl (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := InlCondition.val δ (y := β' ∘ X) (by
      have := ht.map e hValuePos_30.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have t3Impl := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at t3Impl
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, ringHomMapMulVecEq_2, ringHomMapMulVecEq_2, t1]), ringHomMapMulVecEq_2, ringHomMapMulVecEq_2]
    exact (hs.map lam (h2 k u).1.two).toPIdentity (γ.map (residue O)) t3Impl
  refine ⟨c1 + c2, by omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, PureShimuraBounds.subalgebraInProof_2.toFinsetCoeffs σ sz hR (ex ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
    (key ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit), fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (mapMatrixMemTop φ γ.two ((valuationIdentityIdentity_5 γ.two).le hg)), by
      rwa [← mulVec_mulVec, mapMatrixIdentity_7]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.existsBaseDiagonalIdentity (y := y) a
  obtain ⟨s', hs'⟩ := σ.existsBaseDiagonalIdentity (y := y') a'
  obtain ⟨ω, oneMemPow, powBoundInProof⟩ := existsAevalElim (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.existsSubring (Λ := ⊤) (by simpa using oneMemPow)
  obtain ⟨g', -, continuousLinearMapInProof, -⟩ := γ.mulEqOne g1
  refine ⟨g, γ.gMemTop ⟨g1, w, g2, by simpa using oneMemPow⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [subIdentity, (γ.submoduleBound_2 g1).1.singleIdentity_3 continuousLinearMapInProof, hs, hs', show g * ringHomEqSupport H s = ringHomEqSupport H s' * g from Matrix.ext fun p q => ?_, mul_assoc, continuousLinearMapInProof, mul_one, sub_self]
  rw [ringHomEqSupport, ringHomEqSupport, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (powBoundInProof _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end PureShimura.ChevalleyGroups
namespace PureShimura.IntegralLieConnections
open Matrix
open matrixInProof_3 (idealEqFinrank)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.subalgebraMembership_18 {N l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinearImpl R₀) (sz : PureShimuraBounds.subalgebraInProof_2.Sc R₀ H.L) : ∃ c ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 3, ∀ (k : Type) [Field k] [IsAlgClosed k],
    ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) → ∀ ψ : FlipCondition N k, Lie.IsUnitCondition H.L ψ → (∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → ψ *ᵥ y = y) → ψ ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k) := by
  obtain ⟨c, b, -, c1⟩ := PureShimuraBounds.subalgebraInProof_2.existsSubgroupIsUnit hs sz (PureShimuraBounds.subalgebraInProof_2.rBound_8 hR)
  refine ⟨c, b, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.idealMemAdjoin
  refine ChevalleyGroups.gMembership (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem _root_.PureShimuraBounds.subalgebraInProof_2.gMemSubalgebra {N l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinearImpl R₀) (sz : PureShimuraBounds.subalgebraInProof_2.Sc R₀ H.L) :
    ∃ c ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 3, ∀ (k : Type) [Field k], ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : FlipCondition N k),
      g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k) → SubringCondition_20 H μ g → g ∈ ChevalleyGroups.G H (ChevalleyGroups.evalGt ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, _ : c1 ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 3, -, hc1⟩ := PureShimuraBounds.subalgebraInProof_2.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 3, -, hc2Impl⟩ := PureShimuraBounds.subalgebraInProof_2.factorialBound N l H hs R₀ hR sz
  refine ⟨max c1 c2, by omega, fun k _ hok μ g hg hgr => ?_⟩
  have submoduleInProof_165 := subalgebraInProof_100 (le_max_left _ _) hok
  have hLeMaxRightIdentity_17 := subalgebraInProof_100 (le_max_right _ _) hok
  obtain ⟨-, hG1Impl, hx1⟩ := hc1 ⊤ k ⊤ submoduleInProof_165
  obtain ⟨-, mvPolynomialEval_42, -⟩ := hc1 (ChevalleyGroups.evalGt ⊤ μ) k ⊤ submoduleInProof_165
  obtain ⟨hLieIdentity, -, g', -, hgg'⟩ := hG1Impl g hg
  have hdetImpl : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, hgeqImpl⟩ := (hc2Impl ⊤ k hLeMaxRightIdentity_17 μ g hLieIdentity).2 inferInstance hg (isUnitSubalgebra μ g hgr hdetImpl)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, ChevalleyGroups.x H i a * ChevalleyGroups.x H i b = ChevalleyGroups.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, hvImpl, hValuationIdentity_18⟩ := mulEqOne_91 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp hValuationIdentity_18
  obtain ⟨-, -, m', hm', hmm'⟩ := mvPolynomialEval_42 m hm
  have hMulEqMulEqOneComm_3 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have hHmIdentity_3 : SubringCondition_20 H μ m' := (subalgebraInProof_99 ⊤ m' hm').2
  have hAsIdealIff : SubringCondition_25 H (-μ) (u - 1) := unfoldSubalgebra ⊤ ⊤ (-μ) u hu
  have hPv : SubringCondition_25 H μ (v - 1) := unfoldSubalgebra ⊤ ⊤ μ v hvImpl
  have hUEqTwo : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [hgeqImpl]; simp only [mul_assoc]
  have hMulIdentity_36 : SubringCondition_25 H μ (g * (v - 1) * m') := matrixMulApply_11 (matrixMulApply_8 hgr hPv) hHmIdentity_3
  have e : u = g * m' + g * (v - 1) * m' := by rw [hUEqTwo]; noncomm_ring
  have hg' : SubringCondition_20 H μ (g * m') := matrixMulApply_10 hgr hHmIdentity_3
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := hAsIdealIff i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := hMulIdentity_36 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, hMulEqMulEqOneComm_3, mul_one]
  rw [this]; exact hm
theorem _root_.PureShimuraBounds.subalgebraInProof_2.subalgebraIffLie {N l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinearImpl R₀) (sz : PureShimuraBounds.subalgebraInProof_2.Sc R₀ H.L) :
    ∃ c ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 7, ∃ 𝒬 : Finset (MvPolynomial (Fin N) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k], ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) → ∀ g : FlipCondition N k,
        (g ∈ ChevalleyGroups.G H ⊤ ⊤ ↔ Lie.IsUnitCondition H.L g ∧ ∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, _ : c1 ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 3, -, hc1⟩ := PureShimuraBounds.subalgebraInProof_2.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 7, -, hc2Impl⟩ := PureShimuraBounds.subalgebraInProof_2.subgroupEquiv_2 N l H hs R₀ hR sz
  obtain ⟨c3Impl, _, -, hc3⟩ := PureShimuraBounds.subalgebraInProof_2.existsSubgroupMvPolynomial H hs hR sz
  obtain ⟨ofNatCond, _ : ofNatCond ≤ PureShimuraBounds.subalgebraInProof_2.subgroupInProof R₀ 4, -, hc4Impl⟩ := PureShimuraBounds.subalgebraInProof_2.rangeFilterEqMul N l H hs R₀ hR sz
  obtain ⟨ofNatCond_2, _, complexInProof_9⟩ := PureShimuraBounds.subalgebraInProof_2.subalgebraMembership_18 H hs hR sz
  obtain ⟨𝒟, hUnit_5, hMinpolyIdentity_4⟩ := hc2Impl ⊤
  obtain ⟨𝒬, hOff_6, offInProof⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max c3Impl ofNatCond)) ofNatCond_2, by have := PureShimuraBounds.subalgebraInProof_2.subgroupBound hR sz; omega, 𝒬, hOff_6, fun k _ _ hok g => ?_⟩
  have submoduleInProof_165 : ChevalleyGroups.SubringLamCondition c1 (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have hLeMaxRightIdentity_17 : ChevalleyGroups.SubringLamCondition c2 (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have hSubalgebraIdentity_26 : ChevalleyGroups.SubringLamCondition c3Impl (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have hSubalgebraIdentity_24 : ChevalleyGroups.SubringLamCondition ofNatCond (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have addEqZero_9 : ChevalleyGroups.SubringLamCondition ofNatCond_2 (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ submoduleInProof_165
  obtain ⟨hCoeffMembership, polynomialCondition_12⟩ := offInProof k hSubalgebraIdentity_26
  have hMvPolynomialIdentity_14 : ∀ h ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => hCoeffMembership Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (castRingHomIffMvPolynomial g Q).mpr (hMvPolynomialIdentity_14 g hg Q hQ)⟩
  rintro ⟨hLieIdentity, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (castRingHomIffMvPolynomial g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, kkImpl, hkkImpl, e⟩, -⟩ := (hMinpolyIdentity_4 k hLeMaxRightIdentity_17 g).mp hLieIdentity
  rw [hKG] at hkkImpl
  obtain ⟨-, -, hHkIdentity_2, hkk', hHkk⟩ := hG kkImpl hkkImpl
  have hMulEqMulEqOneComm : hHkIdentity_2 * kkImpl = 1 := mul_eq_one_comm.mp hHkk
  set φ := g * hHkIdentity_2 with hφ
  have hφg : φ * kkImpl = g := by rw [hφ, mul_assoc, hMulEqMulEqOneComm, mul_one]
  have hLieEqHkk : Lie.IsUnitCondition H.L φ := lieInProof_34 hLieIdentity (hG hHkIdentity_2 hkk').1
  have hMvPolynomialIdentity_23 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q isMaximalInProof_12 y
    rw [hφ, ← mulVec_mulVec, hQ' Q isMaximalInProof_12, hMvPolynomialIdentity_14 hHkIdentity_2 hkk' Q isMaximalInProof_12]
  obtain ⟨b, -, hb⟩ := hLeMaxRightIdentity_17
  have hMvPolynomialNeRightNeZeroOfMul : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, hHkk, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have hUnit : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [hMvPolynomialNeRightNeZeroOfMul] at hij
    refine hUnit_5 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, hUnit_2, subringInProof_503⟩ := (hc4Impl ⊤ k hSubalgebraIdentity_24).2.2
  have hptImpl : ∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, hNBound_6, hw⟩ := polynomialCondition_12 y (φ *ᵥ y) hy (subalgebraInProof_133 hs φ hUnit y hy) fun P hP => (hMvPolynomialIdentity_23 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := subringInProof_503 w hNBound_6
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, yIdentity_37 ⊤ t ht y hy]⟩
  set P : FlipCondition N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have hAlgebraicNumbersDivisibility : ∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, hSubalgebra_6⟩ : ∃ w ∈ 𝒩, ∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → φ *ᵥ y = w *ᵥ y := by
    by_contra hNeInProof
    push_neg at hNeInProof
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, hyneImpl⟩ := hNeInProof w.1 w.2
      apply hyneImpl
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, hAlgebraicNumbersDivisibility y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := hptImpl (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have hSubalgebraIdentity_25 : w₀ ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k) := (hUnit_2 hw₀).1
  obtain ⟨hUnit_3, -, w₀', hUnit_6, hUnit_4⟩ := hG w₀ hSubalgebraIdentity_25
  have hMulEqMulEqOneComm_2 : w₀' * w₀ = 1 := mul_eq_one_comm.mp hUnit_4
  have hψ : w₀' * φ ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k) := by
    refine complexInProof_9 k addEqZero_9 (w₀' * φ) (lieInProof_34 (hG w₀' hUnit_6).1 hLieEqHkk) fun y hy => ?_
    rw [← mulVec_mulVec, hSubalgebra_6 y hy, mulVec_mulVec, hMulEqMulEqOneComm_2, one_mulVec]
  have : g = w₀ * (w₀' * φ) * kkImpl := by rw [← mul_assoc, hUnit_4, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem hSubalgebraIdentity_25 hψ) hkkImpl
end PureShimura.IntegralLieConnections
