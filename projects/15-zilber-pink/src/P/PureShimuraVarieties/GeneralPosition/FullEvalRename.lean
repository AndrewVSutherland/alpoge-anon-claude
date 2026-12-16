import P.PureShimuraVarieties.GeneralPosition.SubringGtElimBound
import P.PureShimuraVarieties.GeneralPosition.MvPolynomialEqEval
import P.PureShimuraVarieties.GeneralPosition.ToFunLie
import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.G.LtPowSelfAddOneLeExpTheory
open Matrix PureShimura.L PureShimura.RelAevalAllRelData MvPolynomial
variable {D : Dt} {U : CoeffConstantZeroCondition D.n}

variable (D U) in
def nz : CoeffConstantZeroCondition D.n := ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin
theorem iffMemFilterMemUniv {x : MatrixMvPolynomialCondition D.n ℚ} : x ∈ nz D U ↔ ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U := by
  simp only [nz, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun u _ => by rw [mulVecDotProductEq, neg_mem_iff]
theorem submoduleIff_65 {y : MatrixMvPolynomialCondition D.n ℝ} : y ∈ submoduleInProof_2 (nz D U) ↔ ∀ u ∈ U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 U := by
  simp only [L.toRMemSubmodule, iffMemFilterMemUniv, matrixIdentityMapNegEq]
  exact ⟨fun h u a φ => h φ u a, fun h φ u a => h u a φ⟩
variable (D U) in
def grImpl : CoeffConstantZeroCondition (D.n + D.n) := ((nz D U).comap (LinearMap.fst ℚ _ _) ⊓ U.comap (LinearMap.snd ℚ _ _ - LinearMap.fst ℚ _ _)).map (toFunElimBound ℚ)
theorem iffInjIsLocalHom {a b : MatrixMvPolynomialCondition D.n ℚ} : elimBound_2 a b ∈ grImpl D U ↔ a ∈ nz D U ∧ b - a ∈ U :=
  ⟨fun ⟨p, h, e⟩ => by
    obtain ⟨rfl, rfl⟩ := (elimBoundIff_2 p.1 a p.2 b).1 e
    exact h, fun h => ⟨(a, b), h, rfl⟩⟩
theorem elimBoundIffSubmodule {a b : MatrixMvPolynomialCondition D.n ℝ} : elimBound_2 a b ∈ submoduleInProof_2 (grImpl D U) ↔ a ∈ submoduleInProof_2 (nz D U) ∧ b - a ∈ submoduleInProof_2 U := by
  have e : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ elimBound_2 a b = elimBound_2 (φ ∘ a) (φ ∘ b) := fun φ => elimBoundIdentity_5 a b φ
  have e' : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (b - a) = φ ∘ b - φ ∘ a := fun φ => funext fun i => φ.map_sub _ _
  simp only [L.toRMemSubmodule, e, e', iffInjIsLocalHom, forall_and]
theorem sumSub (h : D.Sub U) : (sumInProof D D).Sub (grImpl D U) := fun x hx z hz => by
  obtain ⟨a, b, rfl⟩ := uEqElimBound (n := D.n) (n' := D.n) x
  obtain ⟨a', b', rfl⟩ := uEqElimBound (n := D.n) (n' := D.n) z
  obtain ⟨c, d⟩ := iffInjIsLocalHom.1 hx
  obtain ⟨c', d'⟩ := iffInjIsLocalHom.1 hz
  have e : ad (lieInProof_7 D.L D.L) ℚ (elimBound_2 a b) *ᵥ elimBound_2 a' b' = elimBound_2 (ad D.L ℚ a *ᵥ a') (ad D.L ℚ b *ᵥ b') := by rw [elimBoundIdentity_6, elimBoundIdentity_3]
  refine e.symm ▸ iffInjIsLocalHom.2 ⟨iffMemFilterMemUniv.2 fun u hu => ?_, ?_⟩
  · rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (iffMemFilterMemUniv.1 c _ (iffMemFilterMemUniv.1 c' u hu)) (iffMemFilterMemUniv.1 c' _ (iffMemFilterMemUniv.1 c u hu))
  · have : ad D.L ℚ b *ᵥ b' - ad D.L ℚ a *ᵥ a' =
        ad D.L ℚ (b - a) *ᵥ (b' - a') + ad D.L ℚ a *ᵥ (b' - a') - ad D.L ℚ a' *ᵥ (b - a) := by
      rw [mulVecDotProductEq a', subIdentity]
      simp only [sub_mulVec, mulVec_sub]
      abel
    rw [this]
    exact sub_mem (add_mem (h _ d _ d') (iffMemFilterMemUniv.1 c _ d')) (iffMemFilterMemUniv.1 c' _ d)
theorem elimBoundIffSubmoduleSubmodule {y a b : MatrixMvPolynomialCondition D.n ℝ} (h : D.SubSubmoduleCondition U y) : elimBound_2 a b ∈ (sumInProof D D).submoduleSubmodule (grImpl D U) (elimBound_2 y y) ↔ D.SubSubmoduleCondition U a ∧ b ∈ D.submoduleSubmodule U a := by
  have m := submoduleIff_65.2 h.2.2
  have e : (elimBound_2 a b - elimBound_2 y y ∈ submoduleInProof_2 (grImpl D U)) ↔ a ∈ submoduleInProof_2 (nz D U) ∧ b - a ∈ submoduleInProof_2 U := by
    rw [elimBoundIdentity_4, elimBoundIffSubmodule, sub_sub_sub_cancel_right, Submodule.sub_mem_iff_left _ m]
  exact ⟨fun k => ⟨⟨((elimBoundIff a b).1 k.1).1, h.2.1, submoduleIff_65.1 (e.1 k.2).1⟩, ((elimBoundIff a b).1 k.1).2, (e.1 k.2).2⟩,
    fun k => ⟨(elimBoundIff a b).2 ⟨k.1.1, k.2.1⟩, e.2 ⟨submoduleIff_65.2 k.1.2.2, k.2.2⟩⟩⟩
theorem elimBoundIffSubMembership (lv : F.CanonicalHeightsImpl) {M : ℕ} (h3 : 3 ∣ M) {y p q : MatrixMvPolynomialCondition D.n ℝ} (h : D.SubSubmoduleCondition U y) :
    elimBound_2 p q ∈ fixedFieldMemIcc ((sumInProof D D).subMembership M) ((sumInProof D D).submoduleSubmodule (grImpl D U) (elimBound_2 y y)) ↔
      ∃ a, D.SubSubmoduleCondition U a ∧ p ∈ fixedFieldMemIcc (D.subMembership M) {a} ∧ q ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U a) := by
  constructor
  · rintro ⟨γ, g, u, hu, e⟩
    obtain ⟨α, c, β, d, rfl⟩ := (subMembershipIff_2 lv h3 γ).1 g
    obtain ⟨a, b, rfl⟩ := uEqElimBound (n := D.n) (n' := D.n) u
    obtain ⟨e1, e2⟩ := (elimBoundIff_2 _ _ _ _).1 (e.trans (arithmeticActionEqElimBound α β a b))
    exact ⟨a, ((elimBoundIffSubmoduleSubmodule h).1 hu).1, ⟨α, c, a, rfl, e1⟩, β, d, b, ((elimBoundIffSubmoduleSubmodule h).1 hu).2, e2⟩
  · rintro ⟨a, k, ⟨α, c, _, rfl, rfl⟩, β, d, b, hb, rfl⟩
    exact ⟨evalEqZero α β, (subMembershipIff_2 lv h3 _).2 ⟨α, c, β, d, rfl⟩, elimBound_2 _ b, (elimBoundIffSubmoduleSubmodule h).2 ⟨k, hb⟩, (arithmeticActionEqElimBound α β _ b).symm⟩

theorem rel (ch : N.EqvSymCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (base : SubringBaseCondition) (alg : CharZeroFamCondition) : MvPolynomialCardCondition := by
  intro D M κ _ θ 𝒯 m0 maxLeMaxRightMap B U
  by_cases ex : ∃ y, D.SubSubmoduleCondition U y
  swap
  · exact ⟨{1}, 0, fun y h => (ex ⟨y, h⟩).elim, fun p _ q _ a b _ _ =>
      ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim, fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨y, h⟩ := ex
  obtain ⟨r, Θ, 𝒮, E⟩ := base (sumInProof D D) M m0 maxLeMaxRightMap
  have finrankEqProd : (sumInProof D D).SubSubmoduleCondition (grImpl D U) (elimBound_2 y y) := L.submoduleSpanInduction ⟨(elimBoundIff y y).2 ⟨h.1, h.1⟩, sumSub h.2.1,
    elimBoundIffSubmodule.2 ⟨submoduleIff_65.2 h.2.2, by rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨T, hT, eT⟩ := (alg _ M _ Θ 𝒮 m0 maxLeMaxRightMap E _ _ finrankEqProd).1.1
  obtain ⟨k, mvPolynomialInProof, primeInProof⟩ := B.full
  obtain ⟨l, -, submoduleZMod⟩ := E.full
  have key : ∀ F ∈ T, ∃ f : MvPolynomial (κ ⊕ κ) ℂ, ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (eval (Sum.elim (a • θ p) (b • θ q)) f = 0 ↔ F (elimBound_2 p q) = 0) := fun F hF => by
    obtain ⟨j, P, hP, -, rfl⟩ := hT hF
    have isHomogeneousIdentity : (sumInProof D D).subringInProof_4 M (k * (l * j)) fun u => eval (Θ u) (P ^ k) := by
      rw [show k * (l * j) = l * (j * k) by ring]
      exact (submoduleZMod _ _).2 ⟨_, hP.pow k, fun _ _ => rfl⟩
    obtain ⟨N, Q, R, ho, e⟩ := mvPolynomialEqEval_4 D.X D.X θ θ (fun p q => eval (Θ (elimBound_2 p q)) (P ^ k)) (l * j) (l * j)
      (fun q hq => (primeInProof _ _).1 (subringGtElimBound_2 ch cn lv maxLeMaxRightMap isHomogeneousIdentity hq)) fun p hp => (primeInProof _ _).1 (subringGtElimBound ch cn lv maxLeMaxRightMap isHomogeneousIdentity hp)
    refine ⟨∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i), fun p hp q hq a b a0 b0Impl => ?_⟩
    have : eval (Sum.elim (a • θ p) (b • θ q)) (∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i)) =
        (a * b) ^ (l * j) * eval (Θ (elimBound_2 p q)) P ^ k := by
      rw [← map_pow, show eval (Θ (elimBound_2 p q)) (P ^ k) = _ from e p hp q hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, mvPolynomialIdentity_2 (ho i).1, mvPolynomialIdentity_2 (ho i).2, mul_pow]
      ring
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero a0 b0Impl)), pow_eq_zero_iff mvPolynomialInProof.ne']
  choose! f hf using key
  obtain ⟨𝓡, e⟩ := IsNoetherian.noetherian (Ideal.span (f '' T))
  refine ⟨𝓡, D.minpolyIdentity U y, fun x k => (minpolyIdentityBound_2 h k.1).antisymm (minpolyIdentityBound_2 k h.1), fun p hp q hq a b a0 b0Impl => ?_⟩
  have s : ∀ S : Set (MvPolynomial (κ ⊕ κ) ℂ), (∀ g ∈ S, eval (Sum.elim (a • θ p) (b • θ q)) g = 0) ↔
      Ideal.span S ≤ RingHom.ker (eval (Sum.elim (a • θ p) (b • θ q))) := fun S =>
    ⟨fun h => Ideal.span_le.2 fun g m => RingHom.mem_ker.2 (h g m), fun h g m => RingHom.mem_ker.1 (h (Ideal.subset_span m))⟩
  refine ((s 𝓡).trans ?_).trans (elimBoundIffSubMembership lv maxLeMaxRightMap h)
  rw [show Ideal.span (𝓡 : Set _) = Ideal.span (f '' T) from e, ← s, eT, Set.forall_mem_image]
  exact ⟨fun k => ⟨(elimBoundIff p q).2 ⟨hp, hq⟩, fun F hF => (hf F hF p hp q hq a b a0 b0Impl).1 (k hF)⟩,
    fun k F hF => (hf F hF p hp q hq a b a0 b0Impl).2 (k.2 F hF)⟩

end PureShimura.G.LtPowSelfAddOneLeExpTheory
