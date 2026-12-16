module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition4

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private lemma finsuppEqInl_3 {g M : ℕ} (d : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M →₀ ℕ) :
    Finsupp.weight (elimInProof_39 g M) d = (∑ c, d (Sum.inl c), ∑ c, d (Sum.inr c)) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_sum_type]
  ext <;> simp [elimInProof_39, Prod.fst_sum, Prod.snd_sum]

private lemma aevalIdentity_485 {g M : ℕ}
    {P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ} {j l : ℕ}
    (hP : P.IsWeightedHomogeneous (elimInProof_39 g M) (j, l)) (s r : ℂ)
    (a b : CharZeroDerivationRankGermData g M → ℂ) :
    aeval (Sum.elim (s • a) (r • b)) P = s ^ j * r ^ l * aeval (Sum.elim a b) P := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  rw [finsuppEqInl_3, Prod.mk.injEq] at hw
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw.1, hw.2]
  ring

private abbrev MatrixSiegelCarrier (g : ℕ) : Type :=
  (ℂ × ℂ) × ({τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ))

private def mvPolynomialInProof_899 (g M : ℕ) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ →ₗ[ℂ] (MatrixSiegelCarrier g → ℂ) :=
  LinearMap.pi fun p => (aeval (Sum.elim (p.1.1 • expInProof_4 M p.2.1.1)
    (p.1.2 • fun c => expInProof_2 M p.2.1.1 p.2.2 c))).toLinearMap

private lemma mvPolynomialEqAeval_35 {g M : ℕ}
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (p : MatrixSiegelCarrier g) :
    mvPolynomialInProof_899 g M P p = aeval (Sum.elim (p.1.1 • expInProof_4 M p.2.1.1)
      (p.1.2 • fun c => expInProof_2 M p.2.1.1 p.2.2 c)) P :=
  rfl

private def matrixSiegel_10 (g j l : ℕ) :
    ({τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ) → ℂ) →ₗ[ℂ] (MatrixSiegelCarrier g → ℂ) where
  toFun f p := p.1.1 ^ j * p.1.2 ^ l * f p.2
  map_add' f f' := by funext p; simp [mul_add]
  map_smul' c f := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def mvPolynomialInProof_166 (g M : ℕ) (symInProof : ℕ × ℕ) : Submodule ℂ (MatrixSiegelCarrier g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (elimInProof_39 g M) symInProof).map (mvPolynomialInProof_899 g M)

private lemma rankLeCardinal_2 (hB : MvPolynomialIsWeightedHomogeneous) (g M : ℕ) :
    ∃ K : ℝ, ∀ j l : ℕ, Module.rank ℂ (mvPolynomialInProof_166 g M (j, l)) ≤
      ((⌊K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)⌋₊ : ℕ) : Cardinal) := by
  classical
  obtain ⟨K, hK⟩ := hB g M
  refine ⟨K, fun j l => rank_le fun s hs => ?_⟩
  have hpre : ∀ i : s, ∃ P ∈ weightedHomogeneousSubmodule ℂ (elimInProof_39 g M) (j, l),
      mvPolynomialInProof_899 g M P = ((i : mvPolynomialInProof_166 g M (j, l)) : _) :=
    fun i => Submodule.mem_map.mp (i : mvPolynomialInProof_166 g M (j, l)).2
  choose P hMvPolynomialIdentity_4 hP using hpre
  have hInjectiveEqBy_2 : Function.Injective P := by
    intro a b hab
    have h2 := congrArg (mvPolynomialInProof_899 g M) hab
    rw [hP, hP] at h2
    exact Subtype.ext (Subtype.ext h2)
  have evalEqNatDegree : ∀ i : s, matrixSiegel_10 g j l
      (fun p => aeval (elimInProof_35 M p.1.1 p.2) (P i)) =
        ((i : mvPolynomialInProof_166 g M (j, l)) : _) := by
    intro i
    rw [← hP i]
    funext p
    simp only [matrixSiegel_10, LinearMap.coe_mk, AddHom.coe_mk, mvPolynomialEqAeval_35, elimInProof_35]
    rw [aevalIdentity_485
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mp (hMvPolynomialIdentity_4 i))]
  have hLinearIndependent_3 : LinearIndependent ℂ
      (fun i : s => fun p : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ) =>
        aeval (elimInProof_35 M p.1.1 p.2) (P i)) := by
    apply LinearIndependent.of_comp (matrixSiegel_10 g j l)
    have := hs.map' (mvPolynomialInProof_166 g M (j, l)).subtype (Submodule.ker_subtype _)
    convert this using 1
    funext i
    exact evalEqNatDegree i
  let t := Finset.univ.image P
  let e : s ≃ t := Equiv.ofBijective
    (fun i => ⟨P i, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩)
    ⟨fun a b h => hInjectiveEqBy_2 (congrArg Subtype.val h), fun G => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp G.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hLinearIndependent_2 : LinearIndependent ℂ
      (fun G : t => fun p : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ) =>
        aeval (elimInProof_35 M p.1.1 p.2) G.1) :=
    (linearIndependent_equiv e).mp hLinearIndependent_3
  have hhom : ∀ G ∈ t, G.IsWeightedHomogeneous (elimInProof_39 g M) (j, l) := by
    intro G hG
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hG
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (hMvPolynomialIdentity_4 i)
  have hcard : t.card = s.card := by
    rw [Finset.card_image_of_injective _ hInjectiveEqBy_2, Finset.card_univ, Fintype.card_coe]
  have hbound := hK j l t hhom hLinearIndependent_2
  rw [hcard] at hbound
  exact Nat.le_floor hbound

private lemma rankLeCardinal_3 {ι V : Type} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (W : ι → Submodule ℂ V) (b : ι → ℕ)
    (h : ∀ j ∈ s, Module.rank ℂ (W j) ≤ (b j : Cardinal)) :
    Module.rank ℂ ↥(s.sup W) ≤ ((∑ j ∈ s, b j : ℕ) : Cardinal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, Nat.cast_add]
    exact (Submodule.rank_add_le_rank_add_rank _ _).trans
      (add_le_add (h a (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma mvPolynomialMemRange {g M E : ℕ}
    {P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ} (hP : P.totalDegree ≤ E) :
    mvPolynomialInProof_899 g M P ∈
      (Finset.range (E + 1) ×ˢ Finset.range (E + 1)).sup (mvPolynomialInProof_166 g M) := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdegImpl : ∑ c, d (Sum.inl c) + ∑ c, d (Sum.inr c) ≤ E := by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at h
    omega
  have hjl : (∑ c, d (Sum.inl c), ∑ c, d (Sum.inr c)) ∈
      Finset.range (E + 1) ×ˢ Finset.range (E + 1) := by
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  refine Finset.le_sup (f := mvPolynomialInProof_166 g M) hjl (Submodule.mem_map.mpr ⟨_, ?_, rfl⟩)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr
    (isWeightedHomogeneous_monomial _ _ _ (finsuppEqInl_3 d))

private lemma addGtMvPolynomial_3 {g M N : ℕ}
    (q : Fin N → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
    (hNeInProof : ∀ R : MvPolynomial (Fin N) ℂ, R ≠ 0 → aeval q R ∉ idealMvPolynomial_10 g M) (m : ℕ) :
    LinearIndependent ℂ
      (fun α : Fin N → Fin (m + 1) => mvPolynomialInProof_899 g M (∏ i, q i ^ (α i : ℕ))) := by
  have hmono : LinearIndependent ℂ
      (fun α : Fin N → Fin (m + 1) => (∏ i, X i ^ (α i : ℕ) : MvPolynomial (Fin N) ℂ)) := by
    have hinj : Function.Injective
        (fun α : Fin N → Fin (m + 1) => Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))) := by
      intro a b h
      funext i
      exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
    convert (basisMonomials (Fin N) ℂ).linearIndependent.comp _ hinj using 1
    funext α
    simp only [Function.comp_apply, coe_basisMonomials, monomial_eq, C_1, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [Fintype.linearIndependent_iff] at hmono ⊢
  intro c hc α
  refine hmono c ?_ α
  by_contra hR
  apply hNeInProof _ hR
  rw [idealMvPolynomial_10, mem_vanishingIdeal_iff]
  rintro x ⟨τ, hτ, z, s, r, rfl⟩
  have h := congrFun hc ((s, r), (⟨τ, hτ⟩, z))
  simpa [mvPolynomialEqAeval_35, map_sum, map_prod, map_pow, aeval_X] using h

private lemma totalDegreeLeMul_6 {σ : Type} {N e m : ℕ} (q : Fin N → MvPolynomial σ ℂ)
    (hq : ∀ i, (q i).totalDegree ≤ e) (α : Fin N → Fin (m + 1)) :
    (∏ i, q i ^ (α i : ℕ)).totalDegree ≤ N * e * m := by
  calc (∏ i, q i ^ (α i : ℕ)).totalDegree
      ≤ ∑ i, (q i ^ (α i : ℕ)).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i, (α i : ℕ) * (q i).totalDegree := Finset.sum_le_sum fun i _ => totalDegree_pow _ _
    _ ≤ ∑ _i : Fin N, m * e :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.lt_succ_iff.mp (α i).2) (hq i)
    _ = N * e * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

private lemma powStrictBound_146 {C : ℝ} {m : ℕ} (n : ℕ) (hm : C < m) (hm1 : 1 ≤ m) :
    C * (m : ℝ) ^ (n + 1) < ((m : ℝ) + 1) ^ (n + 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc C * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
        mul_lt_mul_of_pos_right hm (pow_pos hm0 _)
    _ = (m : ℝ) ^ (n + 2) := by ring
    _ < ((m : ℝ) + 1) ^ (n + 2) := pow_lt_pow_left₀ (by linarith) hm0.le (by omega)

private lemma totalDegreeSingleLeSum {g M n : ℕ}
    (q : Fin (n + 3) → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
    (hNeInProof : ∀ R : MvPolynomial (Fin (n + 3)) ℂ, R ≠ 0 → aeval q R ∉ idealMvPolynomial_10 g M) (K : ℝ)
    (hK : ∀ j l : ℕ, Module.rank ℂ (mvPolynomialInProof_166 g M (j, l)) ≤
      ((⌊K * ((j + l + 1 : ℕ) : ℝ) ^ n⌋₊ : ℕ) : Cardinal)) : False := by
  set e : ℕ := 1 + ∑ i, (q i).totalDegree with he
  have hqe : ∀ i, (q i).totalDegree ≤ e := fun i => by
    have := Finset.single_le_sum (f := fun i => (q i).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  set C : ℝ := (1 + max K 0) * (4 * ((n : ℝ) + 3) * e) ^ (n + 2) with hC
  set m : ℕ := ⌈C⌉₊ + 1 with hm
  set E : ℕ := (n + 3) * e * m with hE
  set S := (Finset.range (E + 1) ×ˢ Finset.range (E + 1)).sup (mvPolynomialInProof_166 g M) with hS'
  have hmem : ∀ α : Fin (n + 3) → Fin (m + 1), mvPolynomialInProof_899 g M (∏ i, q i ^ (α i : ℕ)) ∈ S :=
    fun α => mvPolynomialMemRange (totalDegreeLeMul_6 q hqe α)
  have hli := addGtMvPolynomial_3 q hNeInProof m
  have hcard : (((m + 1) ^ (n + 3) : ℕ) : Cardinal) ≤ Module.rank ℂ S := by
    have linearIndependentInProof_54 : LinearIndependent ℂ (fun α => (⟨_, hmem α⟩ : S)) :=
      LinearIndependent.of_comp S.subtype hli
    have := linearIndependentInProof_54.cardinal_le_rank
    simpa [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin] using this
  let b : ℕ × ℕ → ℕ := fun symInProof => ⌊K * ((symInProof.1 + symInProof.2 + 1 : ℕ) : ℝ) ^ n⌋₊
  have hrank := rankLeCardinal_3 (Finset.range (E + 1) ×ˢ Finset.range (E + 1))
    (mvPolynomialInProof_166 g M) b fun symInProof _ => hK symInProof.1 symInProof.2
  have hnatImpl : (m + 1) ^ (n + 3) ≤ ∑ symInProof ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b symInProof :=
    Nat.cast_le.mp (hcard.trans hrank)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hb : ∀ symInProof ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1),
      (b symInProof : ℝ) ≤ max K 0 * (2 * (E : ℝ) + 2) ^ n := by
    intro symInProof hjl
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hjl
    have hjE : ((symInProof.1 + symInProof.2 + 1 : ℕ) : ℝ) ≤ 2 * (E : ℝ) + 2 := by
      have := Finset.mem_range.mp h1
      have := Finset.mem_range.mp h2
      have : symInProof.1 + symInProof.2 + 1 ≤ 2 * E + 2 := by omega
      exact_mod_cast this
    have hpowImpl : ((symInProof.1 + symInProof.2 + 1 : ℕ) : ℝ) ^ n ≤ (2 * (E : ℝ) + 2) ^ n :=
      pow_le_pow_left₀ (by positivity) hjE n
    rcases le_or_gt (K * ((symInProof.1 + symInProof.2 + 1 : ℕ) : ℝ) ^ n) 0 with hneg | hpos
    · simp only [b]
      rw [Nat.floor_of_nonpos hneg, Nat.cast_zero]
      positivity
    · calc (b symInProof : ℝ) ≤ K * ((symInProof.1 + symInProof.2 + 1 : ℕ) : ℝ) ^ n := Nat.floor_le hpos.le
        _ ≤ max K 0 * ((symInProof.1 + symInProof.2 + 1 : ℕ) : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max K 0 * (2 * (E : ℝ) + 2) ^ n := mul_le_mul_of_nonneg_left hpowImpl hK0
  have hm1 : 1 ≤ m := by omega
  have he1 : 1 ≤ e := by omega
  have hE2Impl : 2 * (E : ℝ) + 2 ≤ 4 * ((n : ℝ) + 3) * e * m := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 3) * e * m := by
      have : 1 ≤ (n + 3) * e * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have h2 : (E : ℝ) = ((n : ℝ) + 3) * e * m := by simp [hE]
    linarith
  have hsum : ((∑ symInProof ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b symInProof : ℕ) : ℝ) ≤
      C * (m : ℝ) ^ (n + 2) := by
    push_cast
    calc ∑ symInProof ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), (b symInProof : ℝ)
        ≤ ∑ rangeInProof_127 ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1),
            max K 0 * (2 * (E : ℝ) + 2) ^ n := Finset.sum_le_sum hb
      _ = ((E : ℝ) + 1) * ((E : ℝ) + 1) * (max K 0 * (2 * (E : ℝ) + 2) ^ n) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 * (E : ℝ) + 2) * (2 * (E : ℝ) + 2) * (max K 0 * (2 * (E : ℝ) + 2) ^ n) := by
          have hE0 : (0 : ℝ) ≤ E := E.cast_nonneg
          have hEE : ((E : ℝ) + 1) * ((E : ℝ) + 1) ≤ (2 * (E : ℝ) + 2) * (2 * (E : ℝ) + 2) := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hEE (mul_nonneg hK0 (pow_nonneg (by linarith) _))
      _ = max K 0 * (2 * (E : ℝ) + 2) ^ (n + 2) := by ring
      _ ≤ (1 + max K 0) * (4 * ((n : ℝ) + 3) * e * m) ^ (n + 2) := by
          have hE0 : (0 : ℝ) ≤ E := E.cast_nonneg
          exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hE2Impl _)
            (pow_nonneg (by linarith) _) (by linarith)
      _ = C * (m : ℝ) ^ (n + 2) := by rw [hC, mul_pow]; ring
  have hCm : C < m := by
    rw [hm]
    push_cast
    linarith [Nat.le_ceil C]
  have hlt := powStrictBound_146 (n + 1) hCm hm1
  have hRealEqTrue : ((m : ℝ) + 1) ^ (n + 3) ≤
      ((∑ symInProof ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b symInProof : ℕ) : ℝ) := by
    exact_mod_cast hnatImpl
  linarith

theorem pushNotInProof_10 : ArithmeticAbelianHeightsCondition_78 := by
  intro hB g M q
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨K, hK⟩ := rankLeCardinal_2 hB g M
  exact totalDegreeSingleLeSum q hNeInProof K hK

end Arithmetic.AbelianHeights
