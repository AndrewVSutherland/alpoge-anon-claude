import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.CenterInvariant

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.K.IsComplToBilinCondition
open MvPolynomial Matrix Set Function
open scoped Classical
variable {k σ κ : Type} [Field k] [Fintype σ] [Fintype κ] {d e h R a b j x : ℕ} {f : MvPolynomial σ k}

def ex (μ : σ → Fin (d + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
theorem injectiveInProof_91 : Injective (ex (σ := σ) (d := d)) := fun _ _ e => funext fun i => Fin.ext (DFunLike.congr_fun e i)
variable (d) in
def mNePolynomial : ((σ → Fin (d + 1)) → k) →ₗ[k] MvPolynomial σ k := Fintype.linearCombination k fun μ => monomial (ex μ) 1
theorem coeffEqSum_6 (c : (σ → Fin (d + 1)) → k) (m : σ →₀ ℕ) : (mNePolynomial d c).coeff m = ∑ μ, if ex μ = m then c μ else 0 := by
  simp [mNePolynomial, Fintype.linearCombination_apply, coeff_sum, coeff_monomial]
theorem coeffIdentity_114 (c : (σ → Fin (d + 1)) → k) (μ) : (mNePolynomial d c).coeff (ex μ) = c μ := by simp [coeffEqSum_6, injectiveInProof_91.eq_iff]
theorem coeffImpRight (c : (σ → Fin (d + 1)) → k) (m) : (∃ μ, ex (d := d) μ = m) ∨ ((¬ ∃ μ, ex (d := d) μ = m) ∧ (mNePolynomial d c).coeff m = 0) :=
  (em _).imp_right fun n => ⟨n, (coeffEqSum_6 c m).trans (Finset.sum_eq_zero fun μ _ => if_neg fun e => n ⟨μ, e⟩)⟩
theorem coeffEqF_3 (t : f.totalDegree ≤ d) : mNePolynomial d (fun μ => f.coeff (ex μ)) = f := MvPolynomial.ext _ _ fun m =>
  (coeffImpRight _ m).elim (fun ⟨μ, e⟩ => e ▸ coeffIdentity_114 _ μ) fun ⟨n, z⟩ => z.trans (by_contra fun u => n ⟨fun i => ⟨m i, Nat.lt_succ_of_le
    ((monomial_le_degreeOf i (mem_support_iff.2 (Ne.symm u))).trans ((degreeOf_le_totalDegree f i).trans t))⟩, Finsupp.ext fun _ => rfl⟩)
theorem sumLeCard (μ : σ → Fin (d + 1)) : (ex μ).sum (fun _ e => e) ≤ Fintype.card σ * d :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (μ i).2)
theorem totalDegreeLeCard_2 (c : (σ → Fin (d + 1)) → k) : (mNePolynomial d c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun μ _ =>
  (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le _ _).trans (sumLeCard μ))
theorem qLeSpan {q : Ideal (MvPolynomial σ k)} (l : q = idealMvPolynomial_2 q d) {S : Set _} (s : (q.restrictScalars k).comap (mNePolynomial d) ≤ .span k S) :
    q ≤ .span (mNePolynomial d '' S) := l.trans_le (Ideal.span_le.2 fun f u => Submodule.span_le_restrictScalars k _ _ (by
  rw [← Submodule.map_span]; exact ⟨_, s (show mNePolynomial d _ ∈ q from (coeffEqF_3 u.2).symm ▸ u.1), coeffEqF_3 u.2⟩))
theorem evalEqZero_3 (U : Submodule k (κ → k)) : ∃ g : κ → κ → k, (∀ j, g j ∈ U) ∧ U ≤ .span k (range g) := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun j => p (Pi.single j 1), fun j => (p _).2, fun v m => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨v, .trans ?_
    (congrArg Subtype.val (LinearMap.congr_fun hp ⟨v, m⟩))⟩⟩
  simp only [← Submodule.coe_smul, ← Submodule.coe_sum, ← map_smul, ← map_sum, ← pi_eq_sum_univ' v]
  rfl
theorem isIntegralInProof_15 (K : ContDiffPosOutBoundedContinuousData k R h) {ι : Type} [Fintype ι] (g : ι → κ → MvPolynomial σ k) (r1 : Fintype.card σ ≤ R)
    (r2 : ∀ i j, (g i j).totalDegree ≤ R) (addBound : Fintype.card ι * Fintype.card κ + 1 ≤ R) {I : Ideal (MvPolynomial σ k)}
    (e : ∀ f, f ∈ I ↔ ∀ i, ∃ c : κ → MvPolynomial σ k, ∑ j, c j * g i j = f) : I = idealMvPolynomial_2 I h := le_antisymm (fun f u => by
  choose c hc using (e f).1 u
  obtain ⟨M, m1, prodEqMul⟩ : ∃ M : Matrix ι (Option (ι × κ)) (MvPolynomial σ k), (∀ i j, (M i j).totalDegree ≤ R) ∧
      ∀ y q, (M *ᵥ y) q = ∑ j, y (some (q, j)) * g q j - y none := ⟨of fun q o => o.elim (-1) fun t => if t.1 = q then g q t.2 else 0,
    fun q o => by
      obtain _ | t := o
      · simp
      · simp only [of_apply, Option.elim]
        split_ifs
        exacts [r2 _ _, by simp], fun y q => by
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_ite_irrel, mul_comm, neg_add_eq_sub]⟩
  have v := K _ _ _ M r1 (by rwa [Fintype.card_option, Fintype.card_prod]) m1 (fun o => o.elim f fun t => c t.1 t.2) (funext fun q => by
    rw [prodEqMul]; exact sub_eq_zero.2 (hc q))
  refine Submodule.span_induction (p := fun y _ => y none ∈ idealMvPolynomial_2 I h) (fun y v => Ideal.subset_span ⟨(e _).2 fun q =>
    ⟨fun j => y (some (q, j)), ?_⟩, v.2 none⟩) (zero_mem _) (fun _ _ _ _ => add_mem) (fun a _ _ => Ideal.mul_mem_left _ a) v
  rw [← sub_eq_zero, ← prodEqMul, v.1, Pi.zero_apply]) castDiv
theorem int (K : ContDiffPosOutBoundedContinuousData k R h) {𝒬 : Set (Ideal (MvPolynomial σ k))} (singleMembership : 𝒬.Finite) (l : ∀ q ∈ 𝒬, q = idealMvPolynomial_2 q d) (r1 : Fintype.card σ ≤ R)
    (r2 : Fintype.card σ * d ≤ R) (addBound : 𝒬.ncard * (d + 1) ^ Fintype.card σ + 1 ≤ R) : sInf 𝒬 = idealMvPolynomial_2 (sInf 𝒬) h := by
  have := singleMembership.fintype
  choose g g1 g2 using fun q : 𝒬 => evalEqZero_3 ((q.1.restrictScalars k).comap (mNePolynomial d))
  refine isIntegralInProof_15 K (fun q j => mNePolynomial d (g q j)) r1 (fun _ _ => (totalDegreeLeCard_2 _).trans r2) (by
    rwa [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]) fun f =>
    Submodule.mem_sInf.trans (Subtype.forall'.trans (forall_congr' fun q => ⟨fun u => Ideal.mem_span_range_iff_exists_fun.1 ?_,
      fun ⟨c, e⟩ => e ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (g1 q j)⟩))
  rw [range_comp' (mNePolynomial d)]
  exact qLeSpan (l q q.2) (g2 q) u
def AnalyticOnNhdBallMapsToKroneckerData (U : Set (κ → k)) (i : κ) (Z : Set κ) (c : κ → k) : Prop := c ∈ U ∧ c i = 1 ∧ ∀ j ∈ Z, c j = 0
theorem matrixInProof_247 (U : Submodule k (κ → k)) : U ≤ .span k {c | ∃ i Z, AnalyticOnNhdBallMapsToKroneckerData U i Z c ∧ ∀ c', AnalyticOnNhdBallMapsToKroneckerData U i Z c' → c' = c} := fun x m => by
  induction e : (support x).ncard using Nat.strong_induction_on generalizing x with | _ n ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨y, ⟨y1Impl, y2, hRLeY⟩, u⟩ := (measure fun y : κ → k => (support y).ncard).wf.has_min {y | y ∈ U ∧ y ≠ 0 ∧ support y ⊆ support x} ⟨x, m, z, le_rfl⟩
  obtain ⟨i, n⟩ := ne_iff.1 y2
  replace n : y i ≠ 0 := n
  have w : ∀ v s : κ → k, support v ⊆ support s → support y ⊆ support s → support (v - v i • (y i)⁻¹ • y) ⊂ support s := fun v s p q =>
    ⟨fun j => mt fun r => by simp [notMem_support.1 (mt (@p j) (not_not.2 r)), notMem_support.1 (mt (@q j) (not_not.2 r))],
      fun r => r (q n) (by simp [n])⟩
  rw [← sub_add_cancel x (x i • (y i)⁻¹ • y)]
  refine add_mem (ih _ (e ▸ ncard_lt_ncard (w x x le_rfl hRLeY)) _ (sub_mem m (U.smul_mem _ (U.smul_mem _ y1Impl))) rfl) (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, (support y)ᶜ, ⟨U.smul_mem _ y1Impl, inv_mul_cancel₀ n, fun j r => mul_eq_zero_of_right _ (notMem_support.1 r)⟩,
      fun c ⟨c1, c2, c3Impl⟩ => by_contra fun r => ?_⟩))
  have := w c y (fun j s => by_contra fun t => s (c3Impl j t)) le_rfl
  rw [c2, one_smul] at this
  exact u _ ⟨sub_mem c1 (U.smul_mem _ y1Impl), sub_ne_zero.2 r, this.1.trans hRLeY⟩ (ncard_lt_ncard this)
section
variable [IsAlgClosed k] {S : Set (σ → k)}
theorem idealInclusion {𝓕 : Finset (MvPolynomial σ k)} (h : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) :
    ∀ p ∈ (vanishingIdeal k S).minimalPrimes, ∃ T ⊆ 𝓕, p ∈ (Ideal.span (T : Set (MvPolynomial σ k)) ⊔ ⊥).minimalPrimes := fun p u => by
  have singleMembership := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k)
  obtain ⟨q, a, l⟩ := u.1.1.inf_le' (f := id) (s := {q ∈ 𝓕.powerset.biUnion fun T => (singleMembership (.span T ⊔ ⊥)).toFinset | vanishingIdeal k S ≤ q}) |>.1
    (le_trans (b := vanishingIdeal k S) (fun g v x m => by
      have := RingHom.ker_isPrime (aeval (R := k) x)
      obtain ⟨q, a, l⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (aeval (R := k) x)) (sup_le (Ideal.span_le.2
        fun f (w : f ∈ {f ∈ 𝓕 | aeval x f = 0}) => (Finset.mem_filter.1 w).2) bot_le)
      refine l (Submodule.mem_finsetInf.1 v q (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _),
        (singleMembership _).mem_toFinset.2 a⟩, fun g' v' => (a.1.1.mem_or_mem (y := ∏ f ∈ 𝓕 with aeval x f ≠ 0, f) (a.1.1.radical_le_iff.2 a.1.2
          ((vanishingIdeal_zeroLocus_eq_radical (K := k) _).le fun x' z => by_contra fun n => ?_))).resolve_right fun z => ?_⟩))
      · rw [map_mul, map_prod, ← Ne, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at n
        exact n.1 (v' _ (h x m x' fun f w => ⟨fun e => z f (Ideal.mem_sup_left (Ideal.subset_span (Finset.mem_filter.2 ⟨w, e⟩))),
          fun e => by_contra fun r => n.2 f (Finset.mem_filter.2 ⟨w, r⟩) e⟩))
      exact Finset.prod_ne_zero_iff.2 (fun f w => (Finset.mem_filter.1 w).2) ((map_prod _ _ _).symm.trans (l z))) u.1.2)
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset, Finite.mem_toFinset] at a
  obtain ⟨⟨T, w, w'⟩, a⟩ := a
  exact ⟨T, w, (le_antisymm l (u.2 ⟨w'.1.1, a⟩ l) : q = p) ▸ w'⟩
omit [IsAlgClosed k] [Fintype σ] in
theorem sInfEqVanishingIdeal : sInf (vanishingIdeal k S).minimalPrimes = vanishingIdeal k S := Ideal.sInf_minimalPrimes.trans
  (Ideal.IsRadical.radical fun _ ⟨n, u⟩ x m => pow_eq_zero_iff'.1 ((map_pow _ _ n).symm.trans (u x m)) |>.1)
omit [IsAlgClosed k] [Fintype σ] in
theorem scalarColumnImage (g f : MvPolynomial σ k) : g * f ∈ vanishingIdeal k S ↔ f ∈ sInf {p ∈ (vanishingIdeal k S).minimalPrimes | g ∉ p} := by
  rw [← SetLike.ext_iff.1 sInfEqVanishingIdeal, Submodule.mem_sInf, Submodule.mem_sInf]
  exact forall_congr' fun p => ⟨fun u v => (v.1.1.1.mem_or_mem (u v.1)).resolve_left v.2, fun u v => (em (g ∈ p)).elim
    (Ideal.mul_mem_right _ _) fun n => Ideal.mul_mem_left _ _ (u ⟨v, n⟩)⟩
omit [IsAlgClosed k] in
theorem totalDegreeEqAeval_2 {I : Ideal (MvPolynomial σ k)} (l : ∀ q ∈ I.minimalPrimes, q = idealMvPolynomial_2 q d) {p} (u : p ∈ I.minimalPrimes) :
    ∃ g : MvPolynomial σ k, g.totalDegree ≤ I.minimalPrimes.ncard * d ∧ {q ∈ I.minimalPrimes | g ∉ q} = {p} := by
  have singleMembership := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have := u.1.1
  have : ∀ q ∈ I.minimalPrimes, ∃ g : MvPolynomial σ k, g.totalDegree ≤ d ∧ g ∉ p ∧ (q ≠ p → g ∈ q) := fun q v => by
    by_cases e : q = p
    · exact ⟨1, by simp, (Ideal.ne_top_iff_one p).1 this.ne_top, fun n => (n e).elim⟩
    exact (not_subset.1 (Ideal.span_le.not.1 fun z => e (le_antisymm ((l q v).trans_le z) (u.2 v.1 ((l q v).trans_le z))))).imp
      fun g w => ⟨w.1.2, w.2, fun _ => w.1.1⟩
  choose! g g1 g2 continuousLinearMapInProof using this
  refine ⟨∏ q ∈ singleMembership.toFinset, g q, (totalDegreeLeCard fun q v => g1 q (singleMembership.mem_toFinset.1 v)).trans_eq (by rw [ncard_eq_toFinset_card _ singleMembership]),
    eq_singleton_iff_unique_mem.2 ⟨⟨u, fun z => (Ideal.IsPrime.prod_mem_iff.1 z).elim fun q v => g2 q (singleMembership.mem_toFinset.1 v.1) v.2⟩,
      fun q v => by_contra fun n => v.2 (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem g (singleMembership.mem_toFinset.2 v.1)) (continuousLinearMapInProof q v.1 n))⟩⟩
theorem vanishingIdealIff [CharZero k] {𝓕 : Finset (MvPolynomial σ k)} (i : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S)
    (t : ∀ f ∈ 𝓕, f.totalDegree ≤ d) (d3 : 3 ≤ d) {R' h' N : ℕ} (K : ContDiffPosOutBoundedContinuousData k R h) (K' : ContDiffPosOutBoundedContinuousData k R' h') (he : d ^ 8 ^ Fintype.card σ ≤ e)
    (hN : 2 ^ 𝓕.card * e ≤ N) (r1 : Fintype.card σ ≤ R) (r2 : e * (e + e + e) ≤ R) (addBound : Fintype.card σ ≤ R') (zMod_4 : Fintype.card σ * (h + e) ≤ R')
    (hboundaryEq : N * (h + e + 1) ^ Fintype.card σ + 1 ≤ R') (hideal : h + e ≤ h') (baseInProof_2 : N * (h + e) ≤ h') :
    (vanishingIdeal k S).minimalPrimes.ncard ≤ N ∧ ∀ q ∈ insert (vanishingIdeal k S) (vanishingIdeal k S).minimalPrimes,
      q = idealMvPolynomial_2 q h' ∧ ∃ g : MvPolynomial σ k, g.totalDegree ≤ h' ∧ ∀ f, g * f ∈ vanishingIdeal k S ↔ f ∈ q := by
  have singleMembership := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k)
  have c := fun T (l : T ⊆ 𝓕) => differentialEqAevalAeval (T := T) (idealMvPolynomial_33.mono (by omega)) (fun f m => t f (l m)) d3
  have n : (vanishingIdeal k S).minimalPrimes.ncard ≤ N := (ncard_eq_toFinset_card _ (singleMembership _)).trans_le ((Finset.card_le_card fun q u =>
    Finset.mem_biUnion.2 ((idealInclusion i q ((singleMembership _).mem_toFinset.1 u)).imp fun T v => ⟨Finset.mem_powerset.2 v.1, (singleMembership _).mem_toFinset.2 v.2⟩)).trans
      ((Finset.card_biUnion_le_card_mul _ _ e fun T u => (ncard_eq_toFinset_card _ (singleMembership _)).symm.trans_le ((c T (Finset.mem_powerset.1 u)).1.trans
        he)).trans (Finset.card_powerset 𝓕 ▸ hN)))
  have l : ∀ q ∈ (vanishingIdeal k S).minimalPrimes, q = idealMvPolynomial_2 q (h + e) := fun q u => let ⟨T, a, b⟩ := idealInclusion i q u
    let ⟨_, v, w⟩ := (c T a).2 q b; existsInjective K (w.mono he) (v.trans r1) r2
  refine ⟨n, forall_mem_insert.2 ⟨⟨sInfEqVanishingIdeal (S := S) ▸ int K' (singleMembership _) l addBound zMod_4 ((add_le_add (Nat.mul_le_mul_right _ n) le_rfl).trans hboundaryEq), 1,
    by simp, by simp⟩, fun q u => ⟨((l q u).trans_le (idealSpanMonoLe le_rfl hideal)).antisymm castDiv, (totalDegreeEqAeval_2 l u).imp fun g w =>
      ⟨w.1.trans ((Nat.mul_le_mul_right _ n).trans baseInProof_2), fun f => by rw [scalarColumnImage, w.2, sInf_singleton]⟩⟩⟩⟩
end

def E (j x : ℕ) : ℕ := (fun y => (y + 2) ^ (y + 2))^[j] x
theorem addIdentity_47 (j x : ℕ) : E (j + 1) x = (E j x + 2) ^ (E j x + 2) := iterate_succ_apply' _ _ _
theorem powLeAdd_4 (p : a ≤ E j x) (q : b ≤ E j x) : a ^ b ≤ E (j + 1) x := addIdentity_47 j x ▸
  (Nat.pow_le_pow_left (le_add_right p) b).trans (Nat.pow_le_pow_right (by omega) (le_add_right q))
theorem addBound_377 (p : a ≤ E j x) (q : b ≤ E j x) : (a + 2) * (b + 2) ≤ E (j + 1) x := addIdentity_47 j x ▸
  (Nat.mul_le_mul (add_le_add p le_rfl) (add_le_add q le_rfl)).trans ((sq _).ge.trans (Nat.pow_le_pow_right (by omega) le_add_self))
theorem mulLeAdd_7 (p : a ≤ E j x) (q : b ≤ E j x) : a * b ≤ E (j + 1) x := le_trans (by nlinarith) (addBound_377 p q)
theorem andMono_3 (p : a ≤ E j x) (q : b ≤ E j x) : a + b ≤ E (j + 1) x := le_trans (by nlinarith) (addBound_377 p q)
theorem aLeAdd_4 (p : a ≤ E j x) (i : ℕ) : a ≤ E (j + i) x := i.rec p fun _ u => andMono_3 u (Nat.zero_le _)
theorem analyticAtInProof (p : a ≤ x) : a ≤ E j x := zero_add j ▸ aLeAdd_4 (j := 0) p j
theorem stepIffWIdentityLe (p : a ≤ x) : E j a ≤ E j x := Monotone.iterate (fun a b (l : a ≤ b) =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))) j p
theorem ackBound_33 (y : ℕ) : 2 ^ (y + 2) ≤ ack 3 y := by
  have := Nat.one_le_two_pow (n := y)
  rw [ack_three, pow_add, pow_add]
  omega
theorem idealLeValuationBound (y : ℕ) : (y + 2) * (y + 2) ≤ 2 ^ (y + 3) := by
  induction y with
  | zero => decide
  | succ y ih => have := (y + 2).lt_two_pow_self; rw [Nat.add_right_comm y 1 3, pow_succ]; rw [pow_succ] at ih ⊢; nlinarith
theorem ackBound_16 (j x : ℕ) : E j (ack 6 x) ≤ ack 6 (x + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [addIdentity_47, ← add_assoc, ack_succ_succ]
    refine le_trans ?_ (ack_mono_right 5 ih)
    generalize E j (ack 6 x) = y
    refine le_trans ?_ (((ack_succ_succ 3 y).ge.trans (ack_succ_right_le_ack_succ_left 4 y)))
    refine le_trans ?_ ((ackBound_33 _).trans (ack_mono_right 3 ((ackBound_33 (y + 1)).trans (ack_succ_right_le_ack_succ_left 3 y))))
    exact (Nat.pow_le_pow_left (y + 2).lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos
      (le_add_right (idealLeValuationBound y))))
theorem ackBound_10 (p : 2 * j ≤ x) : E j x ≤ ack 6 x := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ x by omega)
  have := y.lt_two_pow_self
  exact (stepIffWIdentityLe (le_trans (by rw [pow_add]; omega) ((ackBound_33 y).trans (ack_mono_left y (by omega))))).trans (ackBound_16 j y)

end PureShimuraBounds.K.IsComplToBilinCondition
