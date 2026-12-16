import P.TranscendenceValuations.CurveOrbitPoints.ClosedDimCondition

namespace FunctionFieldHeights
open MvPolynomial Height Filter

structure ClosedImpl {F : Type} [Field F] (𝓑 : Subring (ℕ → F)) : Prop where
  inv : ∀ a ∈ 𝓑, (fun s => (a s)⁻¹) ∈ 𝓑
  pick : ∀ {ι : Type} [Finite ι] (a : ι → ℕ → F) (σ : ℕ → ι), (∀ i, a i ∈ 𝓑) → (fun s => a (σ s) s) ∈ 𝓑

theorem ClosedImpl.kernel {F : Type} [Field F] {𝓑 : Subring (ℕ → F)} (memUnivPi : ClosedImpl 𝓑) {ι τ : Type} [Fintype ι]
    (t : Finset τ) (a : τ → ι → ℕ → F) (ha : ∀ j i, a j i ∈ 𝓑)
    (h : ∀ s, ∃ c : ι → F, c ≠ 0 ∧ ∀ j ∈ t, ∑ i, c i * a j i s = 0) :
    ∃ c : ι → ℕ → F, (∀ i, c i ∈ 𝓑) ∧ ∀ s, (fun i => c i s) ≠ 0 ∧ ∀ j ∈ t, ∑ i, c i s * a j i s = 0 := by
  classical
  haveI : Nonempty ι := by
    obtain ⟨c, hc, -⟩ := h 0
    exact ⟨(Function.ne_iff.1 hc).choose⟩
  have key : ∃ T : ι → ι → ℕ → F, (∀ l i, T l i ∈ 𝓑) ∧ ∀ s, (∀ l, ∀ j ∈ t, ∑ i, T l i s * a j i s = 0) ∧
      ∀ c : ι → F, (∀ j ∈ t, ∑ i, c i * a j i s = 0) → ∀ i, ∑ l, c l * T l i s = c i := by
    clear h
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun l i => if l = i then 1 else 0, fun l i => ?_, fun s => ⟨by simp, fun c _ i => by simp [ite_apply]⟩⟩
      dsimp only
      split_ifs
      exacts [one_mem _, zero_mem _]
    | insert j t _ ih =>
      obtain ⟨T, hT, hT'⟩ := ih
      let b : ι → ℕ → F := fun l => ∑ i, T l i * a j i
      have hb : ∀ l, b l ∈ 𝓑 := fun l => sum_mem fun i _ => mul_mem (hT l i) (ha j i)
      have hbs : ∀ l s, b l s = ∑ i, T l i s * a j i s := fun l s => by simp [b]
      have : ∀ s, ∃ l₀, ∀ l, b l s * (b l₀ s)⁻¹ * b l₀ s = b l s := fun s => by
        by_cases h0 : ∃ l, b l s ≠ 0
        · exact ⟨_, fun l => inv_mul_cancel_right₀ h0.choose_spec _⟩
        · push Not at h0
          exact ⟨Classical.arbitrary ι, fun l => by simp [h0]⟩
      choose σ hσ using this
      refine ⟨fun l i s => T l i s - b l s * (b (σ s) s)⁻¹ * T (σ s) i s, fun l i => sub_mem (hT l i) (mul_mem
        (mul_mem (hb l) (memUnivPi.inv _ (memUnivPi.pick b σ hb))) (memUnivPi.pick (fun l => T l i) σ fun l => hT l i)), fun s => ⟨?_, ?_⟩⟩
      · intro l j' hj'
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc _ (T _ _ s), ← Finset.mul_sum]
        rcases Finset.mem_insert.1 hj' with rfl | hj'
        · rw [← hbs, ← hbs, hσ, sub_self]
        · rw [(hT' s).1 l j' hj', (hT' s).1 _ j' hj', mul_zero, sub_self]
      · intro c hc i
        have h1 := (hT' s).2 c fun j' hj' => hc j' (Finset.mem_insert_of_mem hj')
        have h2 : ∑ l, c l * b l s = 0 := by
          rw [← hc j (Finset.mem_insert_self _ _)]
          simp only [hbs, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, h1]
        simp only [mul_sub, Finset.sum_sub_distrib, h1, ← mul_assoc, ← Finset.sum_mul, h2, zero_mul, sub_zero]
  obtain ⟨T, hT, hT'⟩ := key
  have : ∀ s, ∃ l, (fun i => T l i s) ≠ 0 := fun s => by
    obtain ⟨c, hc, hc'⟩ := h s
    by_contra hcon
    push Not at hcon
    exact hc (funext fun i => ((hT' s).2 c hc' i).symm.trans
      (Finset.sum_eq_zero fun l _ => by rw [show T l i s = 0 from congrFun (hcon l) i, mul_zero]))
  choose σ hσ using this
  exact ⟨fun i s => T (σ s) i s, fun i => memUnivPi.pick (fun l => T l i) σ fun l => hT l i, fun s => ⟨hσ s, (hT' s).1 _⟩⟩

section
variable (K : Subfield AlgebraicClosureCarrier) [NumberField K] (J : ℕ → ℝ) (hJImpl : ∀ s, 1 ≤ J s)

def isBoundedAtImInftyGtModularForm : Subring (ℕ → AlgebraicClosureCarrier) where
  carrier := {a | ∃ (a' : ℕ → K) (C : ℝ), ∀ s, a s = a' s ∧ logHeight₁ (a' s) ≤ C * J s}
  one_mem' := ⟨1, 0, fun s => by simp⟩
  zero_mem' := ⟨0, 0, fun s => by simp⟩
  mul_mem' := by
    rintro a b ⟨a', C, ha⟩ ⟨b', C', hb⟩
    refine ⟨a' * b', C + C', fun s => ⟨by simp [(ha s).1, (hb s).1], (logHeight₁_mul_le _ _).trans ?_⟩⟩
    linarith [(ha s).2, (hb s).2]
  add_mem' := by
    rintro a b ⟨a', C, ha⟩ ⟨b', C', hb⟩
    refine ⟨a' + b', totalWeight K * Real.log 2 + C + C', fun s =>
      ⟨by simp [(ha s).1, (hb s).1], (logHeight₁_add_le _ _).trans ?_⟩⟩
    have : (0 : ℝ) ≤ totalWeight K * Real.log 2 := by positivity
    nlinarith [(ha s).2, (hb s).2, hJImpl s]
  neg_mem' := by
    rintro a ⟨a', C, ha⟩
    exact ⟨-a', C, fun s => ⟨by simp [(ha s).1], by simpa [logHeight₁_neg] using (ha s).2⟩⟩

theorem closedInProof_39 : ClosedImpl (isBoundedAtImInftyGtModularForm K J hJImpl) where
  inv := by
    rintro a ⟨a', C, ha⟩
    exact ⟨fun s => (a' s)⁻¹, C, fun s => ⟨by simp [(ha s).1], by simpa [logHeight₁_inv] using (ha s).2⟩⟩
  pick a σ h := by
    choose a' C ha using h
    obtain ⟨M, hM⟩ := Finite.exists_le C
    exact ⟨fun s => a' (σ s) s, M, fun s => ⟨(ha _ s).1, (ha _ s).2.trans
      (mul_le_mul_of_nonneg_right (hM _) (zero_le_one.trans (hJImpl s)))⟩⟩

variable {K}
theorem leMulOfOneLeRightZeroLeLogHeightMem {c : AlgebraicClosureCarrier} (hc : c ∈ K) : (fun _ => c) ∈ isBoundedAtImInftyGtModularForm K J hJImpl :=
  ⟨fun _ => ⟨c, hc⟩, _, fun s => ⟨rfl, le_mul_of_one_le_right (zero_le_logHeight₁ _) (hJImpl s)⟩⟩

theorem evalMembership_14 {A : addSubmonoidInProof AlgebraicClosureCarrier 2} (hA : ∀ α, A.coeff α ∈ K) {y : ℕ → Fin 3 → AlgebraicClosureCarrier}
    (hy : ∀ i, (fun s => y s i) ∈ isBoundedAtImInftyGtModularForm K J hJImpl) : (fun s => eval (y s) A) ∈ isBoundedAtImInftyGtModularForm K J hJImpl := by
  have : (fun s => eval (y s) A) = ∑ α ∈ A.support, (fun _ => A.coeff α) * ∏ i, (fun s => y s i) ^ α i :=
    funext fun s => by simp [eval_eq']
  rw [this]
  exact sum_mem fun α _ => mul_mem (leMulOfOneLeRightZeroLeLogHeightMem J hJImpl (hA α)) (prod_mem fun i _ => pow_mem (hy i) _)

theorem logHeightLeMul_5 {n : ℕ} (a : Fin (n + 1) → ℕ → AlgebraicClosureCarrier) (ha : ∀ i, a i ∈ isBoundedAtImInftyGtModularForm K J hJImpl) (u : ℕ → K)
    (h0 : ∀ s, (fun i => a i s) ≠ 0) (h : ∀ s, ∑ i, a i s * (u s : AlgebraicClosureCarrier) ^ (i : ℕ) = 0) :
    ∃ C : ℝ, ∀ s, logHeight₁ (u s) ≤ C * J s := by
  choose a' C ha using ha
  obtain ⟨M, hM⟩ := Finite.exists_le C
  obtain ⟨c, hc⟩ := sumEqLogHeight (K := K) (n := n)
  refine ⟨(n + 1) * (2 * M) + |c|, fun s => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h0 s)
  have hj' : a' j s ≠ 0 := fun e => hj (by simp [(ha j s).1, e])
  have hle : ∀ i, logHeight₁ (a' i s) ≤ M * J s := fun i =>
    (ha i s).2.trans (mul_le_mul_of_nonneg_right (hM _) (zero_le_one.trans (hJImpl s)))
  have h1 := hc (fun i => a' i s) (u s) (fun e => hj' (congrFun e j)) (Subtype.ext (by
    rw [ZeroMemClass.coe_zero, ← h s]; simp [fun i => (ha i s).1]))
  have h2 := (logHeightBound_19 (fun i => a' i s) hj').trans (Finset.sum_le_card_nsmul _ _ (2 * M * J s) fun i _ => by
    have := logHeight₁_mul_le (a' i s) (a' j s)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at this
    linarith [hle i, hle j])
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h2
  nlinarith [le_abs_self c, abs_nonneg c, hJImpl s]
end

theorem Pt.aDivisibility_2 {k τ : Type} [Field k] [IsAlgClosed k] [CharZero k] (P : Pt k 2) {A : addSubmonoidInProof k 2} {r : ℕ}
    (hA : A.IsHomogeneous r) (t : Finset τ) (x : τ → Fin 3 → k) (ht : r * P.e < t.card) (h0 : ∀ j, x j ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : k, x i ≠ c • x j) (hH : ∀ j ∈ t, eval (x j) P.H = 0) (h : ∀ j ∈ t, eval (x j) A = 0) :
    P.H ∣ A := by
  classical
  refine (P.mvPolynomialIffPowerSeries hA).1 (by_contra fun hNeInProof => ?_)
  choose v hvImpl using fun j : t => P.valuationEqIdeal (h0 j) (hH j j.2)
  have h1 := cardLeMul_3 hA hNeInProof (Finset.univ.image v) fun w hw => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact ((hvImpl j).aevalIff_9 hA).2 (h j j.2)
  rw [Finset.card_image_of_injective _ fun i j e => Subtype.ext (by_contra fun hij => by
    obtain ⟨c, hc⟩ := (hvImpl j).isomorphicImpl (e ▸ hvImpl i)
    exact hx i j hij c hc), ← P.fderivEqElim] at h1
  simp only [Finset.univ_eq_attach, Finset.card_attach] at h1
  exact absurd (by exact_mod_cast h1) (not_le.2 ht)

theorem ClosedDimCondition.eStrictBound {f : EncPrimrecCondition AlgebraicClosureCarrier 2} (o : ClosedDimCondition f) (P : ℕ → Pt AlgebraicClosureCarrier 2)
    (hP : ∀ l, (P 0).H ∣ (f.pow l).pull (P l).H) (hc : ∀ l, l ≠ 0 → IsRelPrime (P 0).H (P l).H)
    (hR : {n | eval (o.x n) (P 0).H = 0}.Infinite) (E : ℕ) : ∃ l, E < (P l).e := by
  classical
  by_contra hcon
  push Not at hcon
  have hx0 : ∀ n, o.x n ≠ 0 := fun n e => o.hNeInProof_5 n (n + 1) (by omega) 0 (by simp [e])
  choose β hβ using fun n => Function.ne_iff.1 (hx0 n)
  obtain ⟨b, b₀, hInrIdentity⟩ : ∃ (b : ℕ) (b₀ : Fin 3), ∀ s, ∃ m l, s ≤ m ∧ l ≠ 0 ∧ eval (o.x m) (P 0).H = 0 ∧
      eval (o.x (m + l)) (P 0).H = 0 ∧ (P l).e = b ∧ β (m + l) = b₀ := by
    by_contra h
    push Not at h
    choose s hs using h
    obtain ⟨S, hS⟩ := Finite.exists_le fun p : Fin (E + 1) × Fin 3 => s p.1 p.2
    obtain ⟨m, hm, hValuationIdentity_2⟩ := hR.exists_gt S
    obtain ⟨n, hn, hmn⟩ := hR.exists_gt m
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
    exact hs _ _ m l ((hS (⟨_, Nat.lt_succ_of_le (hcon l)⟩, β (m + l))).trans hValuationIdentity_2.le) (by omega) hm hn rfl rfl
  choose m l hsmImpl hl hm hn hb hb₀ using hInrIdentity
  set e := (P 0).e with he
  set r := e * (b + e + 2) with hr
  set μ := b + (r + e) with hμ
  obtain ⟨B, hB, hind⟩ := cEqZero_3 (P 0).idealMembershipPrime r
  haveI : Module.Finite AlgebraicClosureCarrier (homogeneousSubmodule (Fin 3) AlgebraicClosureCarrier b) := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
  let ω := Module.finBasis AlgebraicClosureCarrier (homogeneousSubmodule (Fin 3) AlgebraicClosureCarrier b)
  obtain ⟨K₀, _, hK₀, hF₀⟩ := o.algebraMapEqZero_2
  obtain ⟨K₁, _, hK₁⟩ := finiteDimensionalMembership
    ((Finset.univ.biUnion fun i => (B i).coeffs) ∪ Finset.univ.biUnion fun i => (ω i).1.coeffs)
  haveI := numberFieldInProof_2 K₀ K₁
  set K := K₀ ⊔ K₁
  have hK : ∀ n i, o.x n i ∈ K := fun n i => le_sup_left (a := K₀) (hK₀ n i)
  have hcoImpl : ∀ A : addSubmonoidInProof AlgebraicClosureCarrier 2, (∀ c ∈ A.coeffs, c ∈ K₁) → ∀ α, A.coeff α ∈ K := fun A h α => by
    by_cases h0 : A.coeff α = 0
    · rw [h0]; exact zero_mem _
    · exact le_sup_right (a := K₀) (h _ (coeff_mem_coeffs α h0))
  have hBK := fun i => hcoImpl (B i) fun c h => hK₁ c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
  have hAlgebraMapIdentity_66 := fun i => hcoImpl (ω i).1 fun c h =>
    hK₁ c (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
  obtain ⟨a₁, b₁, ha₁, hupImpl, hlowImpl⟩ := o.rankLePow K hK fun i α => le_sup_left (a := K₀) (hF₀ i α)
  have hd : (1 : ℝ) < f.d := by exact_mod_cast o.two_le
  have hJImpl : ∀ s, (1 : ℝ) ≤ (f.d : ℝ) ^ l s := fun s => one_le_pow₀ hd.le
  let u : ℕ → Fin 3 → K := fun n i => transitionMapImpl K (o.x n i) / transitionMapImpl K (o.x n (β n))
  let z : ℕ → Fin 3 → AlgebraicClosureCarrier := fun n => (o.x n (β n))⁻¹ • o.x n
  have hzu : ∀ n i, z n i = u n i := fun n i => by simp [z, u, transitionMapEqC (hK _ _), div_eq_inv_mul]
  have hz : ∀ (n : ℕ) {A : addSubmonoidInProof AlgebraicClosureCarrier 2} {t : ℕ}, A.IsHomogeneous t → (eval (z n) A = 0 ↔ eval (o.x n) A = 0) :=
    fun n A t hA => by
      rw [← aeval_eq_eval, mvPolynomialIdentity_14 hA, mul_eq_zero, aeval_eq_eval]
      exact or_iff_right (pow_ne_zero _ (inv_ne_zero (hβ n)))
  have hdvd : ∀ {y : Fin 3 → AlgebraicClosureCarrier} {H A : addSubmonoidInProof AlgebraicClosureCarrier 2}, eval y H = 0 → H ∣ A → eval y A = 0 := by
    rintro y H _ h ⟨A, rfl⟩
    rw [map_mul, h, zero_mul]
  have hon : ∀ n l, eval (o.x n) (P 0).H = 0 → eval (o.x (n + l)) (P l).H = 0 := fun n l h => by
    rw [o.addIdentity_59]
    exact ((f.pow l).aevalIdentity_22 (o.x n) _).symm.trans (hdvd h (hP l))
  obtain ⟨t, ht, htc⟩ := hR.exists_subset_card_eq (b * b + μ * e + 1)
  obtain ⟨c, hcb, hc'⟩ := (closedInProof_39 K _ hJImpl).kernel t (fun j i s => eval (z (j + l s)) (ω i).1)
    (fun j i => evalMembership_14 _ hJImpl (hAlgebraMapIdentity_66 i) fun i' => ⟨fun s => u (j + l s) i', b₁ * f.d ^ j, fun s => ⟨hzu _ _,
      (maxBound_23 (fun i => transitionMapImpl K (o.x (j + l s) i)) _ _).trans ((hupImpl _).trans (by rw [pow_add, mul_assoc]))⟩⟩)
    fun s => by
      have hH : (P (l s)).H.IsHomogeneous b := hb s ▸ (P (l s)).idealMembershipPrime.2
      have e1 := congrArg Subtype.val (ω.sum_repr ⟨_, hH⟩)
      refine ⟨ω.repr ⟨_, hH⟩, fun e => (P (l s)).idealMembershipPrime.1 (by simpa [e] using e1.symm), fun j hj => ?_⟩
      have := congrArg (eval (z (j + l s))) e1
      rw [(hz _ hH).2 (hon j _ (ht hj))] at this
      simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eval] using this
  set A : ℕ → addSubmonoidInProof AlgebraicClosureCarrier 2 := fun s => ∑ i, c i s • (ω i).1 with hA
  have coeffInProof_56 : ∀ s, (A s).IsHomogeneous b := fun s =>
    Submodule.sum_mem (homogeneousSubmodule (Fin 3) AlgebraicClosureCarrier b) fun i _ => Submodule.smul_mem _ _ (ω i).2
  have hEvalIdentity_10 : ∀ s y, eval y (A s) = ∑ i, c i s * eval y (ω i).1 := fun s y => by simp [hA, smul_eval]
  have hA0Impl : ∀ s, A s ≠ 0 := fun s e => (hc' s).1 (funext (Fintype.linearIndependent_iff.1 ω.linearIndependent _
    (Subtype.ext (by simpa [hA] using e))))
  have gam_3 : ∀ s, (P (l s)).H ∣ A s := fun s => (P (l s)).aDivisibility_2 (coeffInProof_56 s) t (fun j => o.x (j + l s))
    (by rw [hb]; omega) (fun _ => hx0 _) (fun i j hij => o.hNeInProof_5 _ _ (by omega)) (fun j hj => hon j _ (ht hj))
    fun j hj => (hz _ (coeffInProof_56 s)).1 ((hEvalIdentity_10 s _).trans ((hc' s).2 j hj))
  have hAn : ∀ s, ¬ (P 0).H ∣ A s := fun s h => by
    have h1 := totalDegree_le_of_dvd_of_isDomain ((hc _ (hl s)).mul_dvd h (gam_3 s)) (hA0Impl s)
    rw [totalDegree_mul_of_isDomain (P 0).idealMembershipPrime.1 (P _).idealMembershipPrime.1, (coeffInProof_56 s).totalDegree (hA0Impl s)] at h1
    have h2 := hb s
    have h3 := (P 0).valuePos
    unfold Pt.e at h2 h3
    omega
  have key : ∀ i : Fin 3, ∃ C : ℝ, ∀ s, logHeight₁ (u (m s + l s) i) ≤ C * (f.d : ℝ) ^ l s := fun i => by
    let Γ : ℕ → Fin (e * r) ⊕ Fin (μ + 1) → addSubmonoidInProof AlgebraicClosureCarrier 2 := fun s =>
      Sum.elim (fun p => A s * B p) fun q => X i ^ (q : ℕ) * X b₀ ^ (μ - q)
    have hΓ : ∀ s p, (Γ s p).IsHomogeneous μ := by
      rintro s (p | q)
      · exact (coeffInProof_56 s).mul (hB p)
      · have := (isHomogeneous_X_pow (R := AlgebraicClosureCarrier) i q).mul (isHomogeneous_X_pow b₀ (μ - q))
        rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 q.2)] at this
    have logHeightLeFinrank : ∀ s (g : Fin (e * r) ⊕ Fin (μ + 1) → AlgebraicClosureCarrier) y, eval y (∑ p, g p • Γ s p) = ∑ p, g p * eval y (Γ s p) :=
      fun s g y => by simp only [map_sum, smul_eval]
    have hxb : ∀ j i, (fun _ : ℕ => o.x j i) ∈ isBoundedAtImInftyGtModularForm K _ hJImpl := fun j i => leMulOfOneLeRightZeroLeLogHeightMem _ hJImpl (hK j i)
    obtain ⟨g, hgb, hg⟩ := (closedInProof_39 K _ hJImpl).kernel t (fun j p s => eval (o.x j) (Γ s p)) (by
      rintro j (p | q)
      · have : (fun s => eval (o.x j) (Γ s (.inl p))) =
            (∑ i, c i * fun _ => eval (o.x j) (ω i).1) * fun _ => eval (o.x j) (B p) :=
          funext fun s => by simp [Γ, hEvalIdentity_10]
        rw [this]
        exact mul_mem (sum_mem fun i _ => mul_mem (hcb i) (evalMembership_14 _ hJImpl (hAlgebraMapIdentity_66 i) (hxb j))) (evalMembership_14 _ hJImpl (hBK p) (hxb j))
      · exact leMulOfOneLeRightZeroLeLogHeightMem _ hJImpl (c := eval (o.x j) (X i ^ (q : ℕ) * X b₀ ^ (μ - q)))
          (by simpa using mul_mem (pow_mem (hK j i) _) (pow_mem (hK j b₀) _))) fun s => by
      obtain ⟨g, hg, hd⟩ := sumDistinct (P 0).idealMembershipPrime μ (Γ s) (hΓ s) (by
        have : e * (μ + 2) = e * r + r := by rw [hμ]; nth_rewrite 3 [hr]; ring
        simp only [Fintype.card_sum, Fintype.card_fin]
        change e * (μ + 2) < _
        omega)
      exact ⟨g, hg, fun j hj => (logHeightLeFinrank s g _).symm.trans (hdvd (ht hj) hd)⟩
    have hRangeNotMem : ∀ s, (P 0).H ∣ ∑ p, g p s • Γ s p := fun s => (P 0).aDivisibility_2 (r := μ)
      (IsHomogeneous.sum _ _ _ fun p _ => by rw [smul_eq_C_mul]; exact (hΓ s p).C_mul _) t o.x (by rw [← he]; omega) hx0 o.hNeInProof_5
      (fun j hj => ht hj) fun j hj => (logHeightLeFinrank s _ _).trans ((hg s).2 j hj)
    refine logHeightLeMul_5 _ hJImpl (fun q => g (.inr q)) (fun q => hgb _) _ (fun s h0 => (hg s).1 ?_) fun s => ?_
    · have h1 : ∀ q, g (.inr q) s = 0 := congrFun h0
      have h2 : (P 0).H ∣ A s * ∑ p, g (.inl p) s • B p := by
        simpa [Γ, h1, Finset.mul_sum] using hRangeNotMem s
      have h3 := hind _ (((P 0).primeInProof_5.dvd_or_dvd h2).resolve_left (hAn s))
      funext p
      rcases p with p | q
      exacts [congrFun h3 p, h1 q]
    · have h1 := hdvd ((hz _ (P 0).idealMembershipPrime.2).2 (hn s)) (hRangeNotMem s)
      have h2 : eval (z (m s + l s)) (A s) = 0 := (hz _ (coeffInProof_56 s)).2 (hdvd (hon _ _ (hm s)) (gam_3 s))
      have h3 : z (m s + l s) b₀ = 1 := by rw [← hb₀ s]; exact inv_mul_cancel₀ (hβ _)
      rw [logHeightLeFinrank] at h1
      simpa [Γ, h2, h3, ← hzu] using h1
  choose C hC using key
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hlowImpl.and
    (((tendsto_pow_atTop_atTop_of_one_lt hd).const_mul_atTop ha₁).eventually_gt_atTop (∑ i, C i)))
  have h1 := (hs₀ (m s₀ + l s₀) ((hsmImpl s₀).trans (Nat.le_add_right _ _))).1
  have h2 := (hs₀ (m s₀) (hsmImpl s₀)).2
  have h3 := (logHeightBound_19 (fun i => transitionMapImpl K (o.x (m s₀ + l s₀) i)) (j := β (m s₀ + l s₀)) fun e =>
    hβ _ ((transitionMapEqC (hK _ _)).symm.trans (congrArg Subtype.val e))).trans (Finset.sum_le_sum fun i _ => hC i s₀)
  rw [← Finset.sum_mul] at h3
  rw [pow_add, ← mul_assoc] at h1
  exact absurd (le_of_mul_le_mul_right (h1.trans h3) (zero_lt_one.trans_le (hJImpl s₀))) (not_le.2 h2)

end FunctionFieldHeights
