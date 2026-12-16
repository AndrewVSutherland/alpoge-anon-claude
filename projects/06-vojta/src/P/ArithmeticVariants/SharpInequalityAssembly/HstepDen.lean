module
public import P.ArithmeticVariants.GrowthSteps.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial

namespace CharZeroDenCondition

variable {κ : Type} [Field κ]

private theorem powBoundInProof_1170 (b g n : ℕ) : (b + g) ^ (n + 1) ≤ b ^ (n + 1) + (n + 1) * g * (b + g) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ (n + 1) ≤ (b + g) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_add_right b g) _
    calc (b + g) ^ (n + 1 + 1) = (b + g) * (b + g) ^ (n + 1) := by ring
      _ ≤ (b + g) * (b ^ (n + 1) + (n + 1) * g * (b + g) ^ n) := Nat.mul_le_mul_left _ ih
      _ = b ^ (n + 1 + 1) + g * b ^ (n + 1) + (n + 1) * g * (b + g) ^ (n + 1) := by ring
      _ ≤ b ^ (n + 1 + 1) + g * (b + g) ^ (n + 1) + (n + 1) * g * (b + g) ^ (n + 1) := by gcongr
      _ = b ^ (n + 1 + 1) + (n + 1 + 1) * g * (b + g) ^ (n + 1) := by ring

private def mvPolynomialIdeal_3 (σ : Type) [Fintype σ] (M : ℕ) : {n : σ →₀ ℕ | ∀ i, n i ≤ M} ≃ (σ → Fin (M + 1)) where
  toFun n i := ⟨n.1 i, Nat.lt_succ_of_le (n.2 i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ), fun i => by simpa using Fin.is_le (f i)⟩
  left_inv n := by ext; simp
  right_inv f := by ext; simp

private instance (σ : Type) [Fintype σ] (M : ℕ) : FiniteDimensional κ (restrictDegree σ κ M) :=
  have : Finite {n : σ →₀ ℕ | ∀ i, n i ≤ M} := Finite.of_equiv _ (mvPolynomialIdeal_3 σ M).symm
  Module.Finite.of_basis (basisRestrictSupport κ _)

private theorem finrankEqCard_9 (σ : Type) [Fintype σ] (M : ℕ) :
    Module.finrank κ (restrictDegree σ κ M) = (M + 1) ^ Fintype.card σ := by
  rw [restrictDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport κ _), Nat.card_congr (mvPolynomialIdeal_3 σ M),
    Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (M + 1)), Fintype.card_fin, Nat.card_eq_fintype_card]

private theorem pMemRestrictDegree_2 {σ : Type} {p : MvPolynomial σ κ} {M : ℕ} (hp : p.totalDegree ≤ M) :
    p ∈ restrictDegree σ κ M :=
  (mem_restrictDegree _ _ _).2 fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree p i).trans hp)

private theorem finrankLePow_5 {K : Type} [Field K] [Algebra κ K] {s g M : ℕ} (t : Option (Fin s) → K)
    {W : MvPolynomial (Option (Fin s)) κ} (hW : W ≠ 0) (hTotalDegreeLeG : W.totalDegree ≤ g) (hWt : aeval t W = 0)
    (hGLeM : g ≤ M) :
    Module.finrank κ (LinearMap.range ((aeval t).toLinearMap.domRestrict (restrictDegree _ κ M))) ≤
      (s + 1) * g * (M + 1) ^ s := by
  set ev := (aeval t).toLinearMap.domRestrict (restrictDegree (Option (Fin s)) κ M)
  have hmem : ∀ p : restrictDegree (Option (Fin s)) κ (M - g), W * (p : MvPolynomial _ κ) ∈ restrictDegree _ κ M := by
    intro p
    rw [mem_restrictDegree]
    intro m hm i
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul W _ hm)
    have h1 := (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree W i).trans hTotalDegreeLeG)
    have h2 := (mem_restrictDegree _ _ _).1 p.2 b hb i
    simp only [Finsupp.add_apply]
    omega
  let restrictDegreeLinearMap : restrictDegree (Option (Fin s)) κ (M - g) →ₗ[κ] LinearMap.ker ev :=
    { toFun := fun p => ⟨⟨W * p, hmem p⟩, by simp [ev, hWt]⟩
      map_add' := fun p q => by ext; simp [mul_add]
      map_smul' := fun c p => by ext; simp }
  have hinj : Function.Injective restrictDegreeLinearMap := fun p q hpq => by
    have := congrArg (fun x : LinearMap.ker ev => (x.1.1 : MvPolynomial (Option (Fin s)) κ)) hpq
    exact Subtype.ext (mul_left_cancel₀ hW this)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := LinearMap.finrank_range_add_finrank_ker ev
  rw [finrankEqCard_9] at h1 h2
  simp only [Fintype.card_option, Fintype.card_fin] at h1 h2
  have h3 := powBoundInProof_1170 (M - g + 1) g s
  rw [show M - g + 1 + g = M + 1 by omega] at h3
  linarith

private theorem monicEqZero {K : Type} [Field K] [Algebra κ K] {s g h : ℕ} {E : Type} [Fintype E]
    (t : Option (Fin s) → K) {W den : MvPolynomial (Option (Fin s)) κ} (e : E → K)
    (N : E → MvPolynomial (Option (Fin s)) κ) (hW : W ≠ 0) (hTotalDegreeLeG : W.totalDegree ≤ g) (hWt : aeval t W = 0)
    (hden : aeval t den ≠ 0) (hh : 0 < h) (hDenLeH : den.totalDegree ≤ h)
    (hN : ∀ i, (N i).totalDegree ≤ h ∧ aeval t den * e i = aeval t (N i)) (hE : s + 1 ≤ Fintype.card E) :
    ∃ P : MvPolynomial E κ, P ≠ 0 ∧
      P ∈ restrictDegree E κ ((s + 1) * g * (Fintype.card E * h + 1) ^ s) ∧ aeval e P = 0 := by
  have hg : 0 < g := by
    by_contra h0
    have h00Impl : W.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h00Impl
    rw [h00Impl, aeval_C] at hWt
    exact hW (by rw [h00Impl, (map_eq_zero_iff _ (algebraMap κ K).injective).1 hWt, C_0])
  set k := Fintype.card E
  set D := (s + 1) * g * (k * h + 1) ^ s with denInProof_12
  set d := aeval t den
  have hD : g ≤ D := by
    have : 1 ≤ (s + 1) * (k * h + 1) ^ s := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc g = 1 * g := (one_mul g).symm
      _ ≤ (s + 1) * (k * h + 1) ^ s * g := Nat.mul_le_mul_right _ this
      _ = D := by rw [denInProof_12]; ring
  have hk : 1 ≤ k := by omega
  have hGLeM : g ≤ k * D * h := le_trans hD (by
    calc D = 1 * D * 1 := by ring
      _ ≤ k * D * h := Nat.mul_le_mul (Nat.mul_le_mul hk le_rfl) hh)
  set V := LinearMap.range ((aeval t).toLinearMap.domRestrict (restrictDegree (Option (Fin s)) κ (k * D * h)))
  have hV : ∀ m : E →₀ ℕ, (∀ i, m i ≤ D) → d ^ (k * D) * aeval e (monomial m (1 : κ)) ∈ V := by
    intro m hm
    have hsum : ∑ i, m i ≤ k * D := by
      calc ∑ i, m i ≤ ∑ _i : E, D := Finset.sum_le_sum fun i _ => hm i
        _ = k * D := by simp [k]
    refine ⟨⟨den ^ (k * D - ∑ i, m i) * ∏ i, N i ^ m i, pMemRestrictDegree_2 ?_⟩, ?_⟩
    · calc (den ^ (k * D - ∑ i, m i) * ∏ i, N i ^ m i).totalDegree
            ≤ (k * D - ∑ i, m i) * h + ∑ i, m i * h := by
              refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans ?_) ?_)
              · exact Nat.mul_le_mul_left _ hDenLeH
              · refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hN i).1)
        _ = k * D * h := by rw [← Finset.sum_mul, ← add_mul, Nat.sub_add_cancel hsum]
    · simp only [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, map_prod, aeval_monomial,
        map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [← (hN _).2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hsum, d]
  let Φ : restrictDegree E κ D →ₗ[κ] V := LinearMap.codRestrict V
    ((LinearMap.mulLeft κ (d ^ (k * D))) ∘ₗ (aeval e).toLinearMap ∘ₗ (restrictDegree E κ D).subtype) (fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply]
      rw [(p : MvPolynomial E κ).as_sum, map_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [show monomial m ((p : MvPolynomial E κ).coeff m) = (p : MvPolynomial E κ).coeff m • monomial m (1 : κ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
      exact Submodule.smul_mem _ _ (hV m ((mem_restrictDegree _ _ _).1 p.2 m hm)))
  have hlt : Module.finrank κ V < Module.finrank κ (restrictDegree E κ D) := by
    rw [finrankEqCard_9]
    have hM : k * D * h + 1 ≤ D * (k * h + 1) := by nlinarith
    calc Module.finrank κ V ≤ (s + 1) * g * (k * D * h + 1) ^ s := finrankLePow_5 t hW hTotalDegreeLeG hWt hGLeM
      _ ≤ (s + 1) * g * (D * (k * h + 1)) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = (s + 1) * g * (k * h + 1) ^ s * D ^ s := by rw [mul_pow]; ring
      _ = D ^ (s + 1) := by rw [← denInProof_12, pow_succ']
      _ < (D + 1) ^ (s + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _)
      _ ≤ (D + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) hE
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  have hΦ : d ^ (k * D) * aeval e (p : MvPolynomial E κ) = 0 := by
    exact congrArg Subtype.val (LinearMap.mem_ker.1 hp)
  refine ⟨p, fun h0 => hp0 (Subtype.ext h0), p.2, ?_⟩
  exact (mul_eq_zero.1 hΦ).resolve_left (pow_ne_zero _ hden)

private theorem coverIdentity {K ι : Type} [Field K] [Algebra κ K] {s g : ℕ} (t : Option (Fin s) → K)
    (den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ) (f : Option ι → K)
    (hnum : ∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) {x : K}
    (hx : x ∈ Submodule.span κ (Set.range (f ∘ some))) :
    ∃ L : MvPolynomial ι κ, L.totalDegree ≤ 1 ∧ aeval (R := κ) (f ∘ Option.some) L = x ∧
      ∃ N : MvPolynomial (Option (Fin s)) κ, N.totalDegree ≤ g ∧ aeval t den * x = aeval t N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, (totalDegree_X _).le, by simp, num (some i), (hnum _).1, (hnum _).2⟩
  | zero => exact ⟨0, by simp, by simp, 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L, hL, hOneLeLog, N, hN, isIntegralInProof_183⟩ := hx
    obtain ⟨L', hL', hMulIdentity_27, N', hN', indepInProof_45⟩ := hy
    exact ⟨L + L', (totalDegree_add _ _).trans (max_le hL hL'), by simp [hOneLeLog, hMulIdentity_27], N + N',
      (totalDegree_add _ _).trans (max_le hN hN'), by simp [mul_add, isIntegralInProof_183, indepInProof_45]⟩
  | smul c x _ hx =>
    obtain ⟨L, hL, hOneLeLog, N, hN, isIntegralInProof_183⟩ := hx
    exact ⟨c • L, (totalDegree_smul_le _ _).trans hL, by simp [hOneLeLog], c • N, (totalDegree_smul_le _ _).trans hN,
      by rw [map_smul, ← isIntegralInProof_183, mul_smul_comm]⟩

private theorem evalLeNatDegree_3 {σ τ : Type} (v : σ → MvPolynomial τ κ) (hvImpl : ∀ i, (v i).totalDegree ≤ 1)
    (p : MvPolynomial σ κ) : (eval₂ C v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, eval₂_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [eval₂_monomial, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have h2 := le_totalDegree hm
  rw [Finsupp.sum] at h2
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) h2)
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hvImpl i)).trans (mul_one _).le)

private theorem totalDegreeLeCard_4 {σ : Type} [Fintype σ] {p : MvPolynomial σ κ} {D : ℕ}
    (hp : p ∈ restrictDegree σ κ D) : p.totalDegree ≤ Fintype.card σ * D := by
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, m i ≤ ∑ _i : σ, D := Finset.sum_le_sum fun i _ => (mem_restrictDegree _ _ _).1 hp m hm i
    _ = Fintype.card σ * D := by simp

private theorem isIntegralInProof_26 {K : Type} [Field K] [Algebra κ K] {S T : Subalgebra κ K} (hST : S ≤ T) {x : K}
    (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion hST).toRingHom (RingHom.id K) (RingHom.ext fun _ => rfl) hx

private theorem sqrtLeExp {a s g : ℕ} {G G' : ℕ → ℕ} (hstepImpl : MatrixTranslateIsSymmPhaseCases a G G') (hs : s ≤ a) :
    (s + 1) * ((s + 1) * g * ((s + 1) * (g + 1) + 1) ^ s) ≤ G' g := by
  obtain ⟨⟨-, hcastInProof⟩, h9Impl⟩ := hstepImpl
  have h1 : s + 1 ≤ a + g + 2 := by omega
  have h2 : g ≤ a + g + 2 := by omega
  have h3 : (s + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by nlinarith
  have hG : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega : x ≤ a + x + 2) (Nat.le_self_pow (by positivity) _)) (hcastInProof x)
  have hitImpl : ∀ m y, y ≤ G^[m] y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hG _)
  calc (s + 1) * ((s + 1) * g * ((s + 1) * (g + 1) + 1) ^ s)
      ≤ (a + g + 2) * ((a + g + 2) * (a + g + 2) * ((a + g + 2) ^ 2) ^ s) := by gcongr
    _ = (a + g + 2) ^ (2 * s + 3) := by rw [← pow_mul]; ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ ≤ G g := hcastInProof g
    _ ≤ G^[8] (G g) := hitImpl 8 (G g)
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := h9Impl g

end CharZeroDenCondition

open CharZeroDenCondition in
theorem hstepDen : DenCondition_3 := by
  intro hlinImpl hminImpl a G G' hstepImpl g s κ K ι _ _ _ _ _ t W den num f hs hW hTotalDegreeLeG hWt torsionPoints hden hnum ht hint
  classical
  set A := Algebra.adjoin κ (Set.range (f ∘ some))
  let z : ι → A := fun i => ⟨f (some i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hz : Algebra.adjoin κ (Set.range z) = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    rfl
  obtain ⟨n, ψ, hψ, hSubmoduleIdentity_58, hRestrictDegree⟩ := hlinImpl κ A ι z hz
  set commutesRingHom : Fin n → K := A.val ∘ ψ
  have hAlgebraicIndependentEqMap : AlgebraicIndependent κ commutesRingHom := hψ.map' Subtype.val_injective
  have hMvPolynomialIdentity_139 : ∀ i, ∃ L : MvPolynomial ι κ, L.totalDegree ≤ 1 ∧ aeval (R := κ) (f ∘ Option.some) L = commutesRingHom i ∧
      ∃ N : MvPolynomial (Option (Fin s)) κ, N.totalDegree ≤ g ∧ aeval t den * commutesRingHom i = aeval t N := by
    intro i
    refine coverIdentity t den num f hnum ?_
    have := Submodule.mem_map_of_mem (f := A.val.toLinearMap) (hSubmoduleIdentity_58 i)
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  choose restrictDegreeInProof_2 restrictDegreeInProof_4 using hMvPolynomialIdentity_139
  set R := Algebra.adjoin κ (Set.range commutesRingHom)
  have hRA : R ≤ A := Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (ψ i).2)
  have hToRIdentity : (Algebra.adjoin κ (Set.range ψ)).map A.val = R := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
  have hyR : IsIntegral R (f none) := by
    let _ : Algebra R A := (Subalgebra.inclusion hRA).toRingHom.toAlgebra
    have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral R A := ⟨fun x => by
      let φ : Algebra.adjoin κ (Set.range ψ) →+* R := ((Subalgebra.equivOfEq _ _ hToRIdentity).toAlgHom.comp
        (Subalgebra.equivMapOfInjective _ A.val Subtype.val_injective).toAlgHom).toRingHom
      exact IsIntegral.map_of_comp_eq φ (RingHom.id A) (RingHom.ext fun _ => rfl) (hRestrictDegree.isIntegral x)⟩
    exact isIntegral_trans _ hint
  let FlipCondition := AlgebraicIndependent.matroid κ K
  have hI : FlipCondition.Indep (Set.range commutesRingHom) := AlgebraicIndependent.matroid_indep_iff.2 hAlgebraicIndependentEqMap.to_subtype_range
  obtain ⟨J, hJImpl, hAlgebraMapEqBy_7⟩ := hI.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range (t ∘ some)))
    (by simp [FlipCondition])
  have hJX : J ⊆ Set.range commutesRingHom ∪ Set.range (t ∘ some) := hJImpl.subset
  have hFiniteRangeIdentity_2 : J.Finite := ((Set.finite_range _).union (Set.finite_range _)).subset hJX
  let _ := hFiniteRangeIdentity_2.fintype
  have hAlgebraicIndependentIdentity : AlgebraicIndependent κ ((↑) : J → K) := AlgebraicIndependent.matroid_indep_iff.1 hJImpl.indep
  have hsJImpl : s ≤ Fintype.card J := by
    have h1 := (AlgebraicIndependent.matroid_indep_iff.2 ht.to_subtype_range).encard_le_eRk_of_subset
      (M := FlipCondition) (X := Set.range commutesRingHom ∪ Set.range (t ∘ some)) Set.subset_union_right
    rw [← hJImpl.encard_eq_eRk, ht.injective.encard_range, Set.encard_eq_coe_toFinset_card, Set.toFinset_card,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hRangeMvPolynomial : ∀ x ∈ Set.range commutesRingHom ∪ Set.range (t ∘ some), ∃ N : MvPolynomial (Option (Fin s)) κ,
      N.totalDegree ≤ g + 1 ∧ aeval t den * x = aeval t N := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨-, -, N, hN, isIntegralInProof_183⟩ := restrictDegreeInProof_4 i
      exact ⟨N, hN.trans (Nat.le_succ g), isIntegralInProof_183⟩
    · refine ⟨X (some i) * den, (totalDegree_mul _ _).trans ?_, by simp [mul_comm]⟩
      rw [totalDegree_X]
      omega
  choose restrictDegreeInProof_3 hNLeJ using fun x : J => hRangeMvPolynomial x (hJX x.2)
  have hJs : Fintype.card J ≤ s := by
    by_contra hlt
    obtain ⟨P, hP0, -, hP⟩ := monicEqZero t ((↑) : J → K) restrictDegreeInProof_3 hW hTotalDegreeLeG hWt hden (Nat.succ_pos g)
      (torsionPoints.trans (Nat.le_succ g)) hNLeJ (by convert Nat.succ_le_of_lt (not_le.1 hlt) using 1)
    exact hP0 (hAlgebraicIndependentIdentity.eq_zero_of_aeval_eq_zero P hP)
  have hJn : Nat.card J = s := by rw [← Fintype.card_eq_nat_card]; omega
  have hcard : Fintype.card (Option J) = s + 1 := by rw [Fintype.card_option, Fintype.card_eq_nat_card, hJn]
  obtain ⟨P, hP0, hPdeg, hP⟩ := monicEqZero (E := Option J) t (fun o => o.elim (f none) (↑))
    (fun o => o.elim (num none) restrictDegreeInProof_3) hW hTotalDegreeLeG hWt hden (Nat.succ_pos g) (torsionPoints.trans (Nat.le_succ g))
    (fun o => by
      cases o with
      | none => exact ⟨(hnum none).1.trans (Nat.le_succ g), (hnum none).2⟩
      | some x => exact hNLeJ x) (by omega)
  rw [hcard] at hPdeg
  have hHPdegIdentity_2 := totalDegreeLeCard_4 hPdeg
  rw [hcard] at hHPdegIdentity_2
  have hbound := sqrtLeExp (g := g) hstepImpl hs
  have hyJImpl : IsIntegral (Algebra.adjoin κ (Set.range ((↑) : J → K))) (f none) :=
    isIntegralInProof_26 (Algebra.adjoin_mono (by rw [Subtype.range_coe]; exact hAlgebraMapEqBy_7)) hyR
  obtain ⟨submoduleInProof_24, hSubmodule_40, hSubmodule_41, hSubmodule_38, hPolynomialGtAlgebraMap⟩ := hminImpl κ K J (↑) (f none) _ P hAlgebraicIndependentIdentity hyJImpl hP0 hHPdegIdentity_2 hP
  set SubmoduleInrInlCondition : Set K := J \ Set.range commutesRingHom
  let S := Algebra.adjoin R {f none}
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by simpa using hyR)
  have hT : AlgebraicIndependent S ((↑) : SubmoduleInrInlCondition → K) := by
    have hinj : Function.Injective
        (fun o : SubmoduleInrInlCondition ⊕ Fin n => (o.elim (fun x => ⟨x.1, Set.sdiff_subset x.2⟩) (fun i => ⟨commutesRingHom i, hAlgebraMapEqBy_7 ⟨i, rfl⟩⟩) : J)) := by
      intro o o' h
      rcases o with x | i <;> rcases o' with y | j
      · have h' : (x : K) = y := congrArg (fun u : J => (u : K)) h
        exact congrArg Sum.inl (Subtype.ext h')
      · have h' : (x : K) = commutesRingHom j := congrArg (fun u : J => (u : K)) h
        exact absurd ⟨j, h'.symm⟩ ((Set.mem_sdiff _).1 x.2).2
      · have h' : commutesRingHom i = y := congrArg (fun u : J => (u : K)) h
        exact absurd ⟨i, h'⟩ ((Set.mem_sdiff _).1 y.2).2
      · have h' : commutesRingHom i = commutesRingHom j := congrArg (fun u : J => (u : K)) h
        exact congrArg Sum.inr (hAlgebraicIndependentEqMap.injective h')
    have hsum : AlgebraicIndependent κ (Sum.elim ((↑) : SubmoduleInrInlCondition → K) commutesRingHom) := by
      convert hAlgebraicIndependentIdentity.comp _ hinj using 1
      funext o
      cases o <;> rfl
    exact (AlgebraicIndependent.sumElim_iff.1 hsum).2.extendScalars_of_isIntegral S
  have hmemS : ∀ x ∈ Set.range commutesRingHom, x ∈ S := fun x hx =>
    Subalgebra.algebraMap_mem S (⟨x, Algebra.subset_adjoin hx⟩ : R)
  let v : J → MvPolynomial SubmoduleInrInlCondition S := fun x =>
    if hx : (x : K) ∈ Set.range commutesRingHom then C ⟨x, hmemS x hx⟩ else X ⟨x, Set.mem_sdiff_of_mem x.2 hx⟩
  let φ : MvPolynomial J κ →+* MvPolynomial SubmoduleInrInlCondition S :=
    eval₂Hom ((C : S →+* MvPolynomial SubmoduleInrInlCondition S).comp ((algebraMap R S).comp (algebraMap κ R))) v
  have key1Impl : (aeval ((↑) : SubmoduleInrInlCondition → K) : MvPolynomial SubmoduleInrInlCondition S →ₐ[S] K).toRingHom.comp φ =
      (aeval ((↑) : J → K)).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun x => ?_)
    · simp [φ]
    · simp only [φ, v, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      split_ifs with hx
      · rw [aeval_C]; rfl
      · rw [aeval_X]
  set y0Impl : S := ⟨f none, Algebra.self_mem_adjoin_singleton R _⟩
  have hAevalGtElim : submoduleInProof_24.eval₂ φ (C y0Impl) = 0 := by
    refine hT.eq_zero_of_aeval_eq_zero _ ?_
    have := Polynomial.hom_eval₂ submoduleInProof_24 φ (aeval ((↑) : SubmoduleInrInlCondition → K) : MvPolynomial SubmoduleInrInlCondition S →ₐ[S] K).toRingHom (C y0Impl)
    have hC : (aeval ((↑) : SubmoduleInrInlCondition → K) : MvPolynomial SubmoduleInrInlCondition S →ₐ[S] K).toRingHom (C y0Impl) = f none := aeval_C _ _
    rw [key1Impl, hC] at this
    exact this.trans hPolynomialGtAlgebraMap
  let ρ : MvPolynomial SubmoduleInrInlCondition S →+* K := (algebraMap S K).comp constantCoeff
  have h0 : submoduleInProof_24.eval₂ (ρ.comp φ) (f none) = 0 := by
    have := Polynomial.hom_eval₂ submoduleInProof_24 φ ρ (C y0Impl)
    rw [hAevalGtElim, map_zero] at this
    convert this.symm using 2
    simp [ρ, y0Impl]
  let ℓ : J → MvPolynomial ι κ := fun x => if hx : (x : K) ∈ Set.range commutesRingHom then restrictDegreeInProof_2 hx.choose else 0
  have hℓ : ∀ x, (ℓ x).totalDegree ≤ 1 := fun x => by
    simp only [ℓ]
    split_ifs with hx
    · exact (restrictDegreeInProof_4 _).1
    · simp
  have key2Impl : (aeval (f ∘ some)).toRingHom.comp (eval₂Hom C ℓ) = ρ.comp φ := by
    refine ringHom_ext (fun r => ?_) (fun x => ?_)
    · simp [ρ, φ]
    · simp only [ℓ, ρ, φ, v, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      split_ifs with hx
      · rw [(restrictDegreeInProof_4 _).2.1, hx.choose_spec, constantCoeff_C]; rfl
      · rw [map_zero, constantCoeff_X, map_zero]
  refine ⟨submoduleInProof_24.map (eval₂Hom C ℓ), hSubmodule_40.map _, Polynomial.natDegree_map_le.trans (hSubmodule_41.trans hbound),
    fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (evalLeNatDegree_3 ℓ hℓ _).trans ((hSubmodule_38 k).trans hbound)
  · rw [Polynomial.eval₂_map, key2Impl]
    exact h0

end Arithmetic.V.GrowthSteps
