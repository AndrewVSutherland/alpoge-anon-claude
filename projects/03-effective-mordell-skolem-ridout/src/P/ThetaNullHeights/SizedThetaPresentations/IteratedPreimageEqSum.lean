module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn
public import P.ThetaNullHeights.SizedThetaPresentations.AlgebraMap
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Fintype
open scoped Nat

variable {g : ℕ}

private theorem boundedDegree_15 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_35 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem boundedDegreeMvPolynomial_60 {ι : Type} {m : ℕ} (γ : Fin m → ι) :
    Bounded m (∏ i, X (γ i) : MvPolynomial ι ℤ) := by
  have hX := (boundedDegree_2 ι ι 1 1 0 0).2.2.1
  have := ((boundedDegree_2 ι (Fin m) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun i => X (γ i))
    fun i _ => hX (γ i)).2
  simpa using this

private theorem boundedDegreeWeightedHomogeneous_3 {Λ : Type} {wt : Λ → ℕ} {g : ℕ} {P : MvPolynomial Λ ℤ} (hP : Bounded g P)
    (d : ℕ) : Bounded g (weightedHomogeneousComponent wt d P) := by
  classical
  have hsub : (weightedHomogeneousComponent wt d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent wt d P).support,
        ((weightedHomogeneousComponent wt d P).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent wt d P).support, (P.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := ha
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha'
        simp [coeff_weightedHomogeneousComponent, ha'.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem algOfSize {K τ : Type} [Field K] {y₀ : τ → K} {g g' : ℕ} (h : g ≤ g') {z : K}
    (hz : AlgOfSize g y₀ z) : AlgOfSize g' y₀ z := by
  obtain ⟨P, hP0, hP, hPz⟩ := hz
  exact ⟨P, hP0, boundedDegree_15 h hP, hPz⟩

private theorem algOfSizeAeval {G : ℕ → ℕ} (toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {Λ : Type} (x : Λ → E.K)
    {g : ℕ} (hx : ∀ l, AlgOfSize g E.y (x l)) {P : MvPolynomial Λ ℤ} (hP : Bounded g P) :
    AlgOfSize (G g) E.y (aeval x P) :=
  (toSInProof E g Λ).1 x _ hx ⟨P, 1, hP, boundedDegreeMvPolynomial_35 g, by simp, by simp⟩

private theorem aevalMembership_23 {Λ K : Type} [Field K] [CharZero K] (N : ℕ) (x : Λ → K)
    (P : MvPolynomial Λ ℤ) : aeval x P ∈ subringInProof_59 N x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

private theorem sumEqOne_11 {A θ : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (hspanImpl : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ u : θ → A, ∑ a, u a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ hspanImpl n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)


theorem iteratedPreimageEqSum {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ}
    (heightLeFinrank : AlgebraicIndependentFamCondition s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded s (H i)) (hH0 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (inlInr : 0 < N) (hN : (G^[25] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (wt : Λ → ℕ) (hwt : ∀ l, wt l ≤ s)
    (hgr : ∀ F : MvPolynomial Λ ℤ, aeval w F = 0 → ∀ d, aeval w (weightedHomogeneousComponent wt d F) = 0)
    (σ : K →+* K) (algebraMapInProof_169 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    (powersInProof : ∀ a, σ (y a) = y a)
    {θ : Type} [Fintype θ] (t : θ → Λ) (ht : ∀ a, wt (t a) = 1)
    (hspanImpl : ∀ i, Ideal.span (Set.range fun a => algebraMap R (localizationAwayMap K (D i)) (w (t a))) = ⊤) (m : ℕ)
    (hm : m ≤ G^[21] s) (hp : ∀ i, Module.Projective (localizationAwayMap K (D i)) (iteratedPreimage (localizationAwayMap K (D i)) y m)) :
    ∃ (L d : ℕ) (V : Fin L → (Fin m → ι) → MvPolynomial Λ ℤ)
      (l : ∀ i, Fin L → iteratedPreimage (localizationAwayMap K (D i)) y m →ₗ[localizationAwayMap K (D i)] localizationAwayMap K (D i)),
      L ≤ G^[40] s ∧ d ≤ G^[40] s ∧ (∀ j γ, Bounded (G^[40] s) (V j γ) ∧ (V j γ).IsWeightedHomogeneous wt d) ∧
      (∀ i j γ, l i j ⟨depInProof_12 y γ, depMemIteratedPreimage _ _ _⟩ = algebraMap R (localizationAwayMap K (D i)) (aeval w (V j γ))) ∧
      ∀ i, ∃ t' : Fin L → iteratedPreimage (localizationAwayMap K (D i)) y m, ∀ u, u = ∑ j, l i j u • t' j := by
  classical
  obtain ⟨⟨⟨-, toSInProof, -⟩, -⟩, -, ⟨-, -, hconstInProof_2, -⟩⟩ := hA
  obtain ⟨τ, _, y₀, h₀, hHasSumEqBy, hcard, hsz'⟩ := heightLeFinrank
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk K τ y₀ h₀
  set x : Λ → K := fun l => algebraMap R K (w l) with hxdef
  have hx : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval x P := fun P =>
    (aeval_algebraMap_apply K w P).symm
  have hxs : ∀ l, AlgOfSize s y₀ (x l) := fun l => hsz' (Sum.inl l)
  have hysImpl : ∀ a, AlgOfSize s y₀ (y a) := fun a => hsz' (Sum.inr a)
  have hLatticeIff : Fintype.card Λ ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have hAddBound_27 : Fintype.card ι ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have it : ∀ n, G (G^[n] s) = G^[n + 1] s := fun n => (Function.iterate_succ_apply' G n s).symm
  have up : ∀ {i j : ℕ} {z : ℕ}, z ≤ G^[i] s → i ≤ j → z ≤ G^[j] s := fun hz hij => hG.up hz hij
  have hs : ∀ n, s ≤ G^[n] s := fun n => hG.bLePow n s
  have hmono : ∀ γ : Fin m → ι, AlgOfSize (G^[22] s) y₀ (depInProof_12 y γ) := by
    intro γ
    rw [← it 21]
    exact (toSInProof E (G^[21] s) ι).1 y _ (fun a => algOfSize (hs 21) (hysImpl a))
      ⟨∏ i, X (γ i), 1, boundedDegree_15 hm (boundedDegreeMvPolynomial_60 γ), boundedDegreeMvPolynomial_35 _, by simp,
        by simp [depInProof_12, map_prod]⟩
  have hPowBound_83 : Fintype.card (Fin m → ι) ≤ G^[22] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.derivIdealSheafIterate_pow_le (hAddBound_27.trans (hs 21)) hm
  have hfx : ∀ n, E.FamImpl (G^[n] s) x := fun n =>
    ⟨hHasSumEqBy.trans (hs n), hLatticeIff.trans (hs n), fun l => algOfSize (hs n) (hxs l)⟩
  let v₁ : (Fin m → ι) × Unit → K := fun p => depInProof_12 y p.1
  have hFamIdentity_14 : E.FamImpl (G^[22] s) v₁ :=
    ⟨hHasSumEqBy.trans (hs 22), by simpa [Fintype.card_prod] using hPowBound_83, fun p => hmono p.1⟩
  obtain ⟨b₁, hSubtypeIdentity_9, hWeightedHomogeneousComponent_4, hWeightedHomogeneousComponent_3⟩ := hconstInProof_2 E (G^[22] s) Λ (Fin m → ι) Unit x v₁ (hfx 22) hFamIdentity_14 hPowBound_83
  have hBoundedDegreeIdentity_20 : ∀ i j, Bounded (G^[23] s) (b₁ i j) := fun i j => by rw [← it 22]; exact hSubtypeIdentity_9 i j
  let v₂ : (Fin m → ι) × Fin (G (G^[22] s)) → K := fun p => aeval x (b₁ p.2 p.1)
  have hFamEqBy_2 : E.FamImpl (G^[24] s) v₂ := by
    refine ⟨hHasSumEqBy.trans (hs 24), ?_, fun p => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, it 22]
      exact hG.mulLeMax (up hPowBound_83 (by norm_num)) le_rfl
    · rw [← it 23]
      exact algOfSizeAeval toSInProof E x (fun l => algOfSize (hs 23) (hxs l)) (hBoundedDegreeIdentity_20 _ _)
  obtain ⟨c, hCBound_2, mvPolynomialOptionEquivPolynomialAdjoinInProof, hGenEqBy_3⟩ :=
    hconstInProof_2 E (G^[24] s) Λ (Fin m → ι) (Fin (G (G^[22] s))) x v₂ (hfx 24) hFamEqBy_2 (up hPowBound_83 (by norm_num))
  have hUnivEqBy_2 : ∀ i j, Bounded (G^[25] s) (c i j) := fun i j => by rw [← it 24]; exact hCBound_2 i j
  have hR : ∀ (N : ℕ) (r : R), algebraMap R K r ∈ subringInProof_59 N x := fun N r => by
    obtain ⟨P, rfl⟩ := hw r
    rw [hx]
    exact aevalMembership_23 N x P
  have hAevalEqBy_24 : ∀ j, UnivSupCondition_2 R y m fun γ => aeval x (c j γ) := by
    intro j b hb
    obtain ⟨z, hz⟩ := hWeightedHomogeneousComponent_3 (G (G^[22] s))! (Nat.factorial_ne_zero _) dvd_rfl
      (fun γ => ⟨_, hR _ (b γ)⟩) (fun _ => by simpa [v₁] using hb)
    calc ∑ γ, algebraMap R K (b γ) * aeval x (c j γ)
        = ∑ γ, (∑ k, (z k : K) * aeval x (b₁ k γ)) * aeval x (c j γ) :=
          Finset.sum_congr rfl fun γ _ => by rw [← hz γ]
      _ = ∑ k, (z k : K) * ∑ γ, aeval x (c j γ) * v₂ (γ, k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = 0 := by simp only [mvPolynomialOptionEquivPolynomialAdjoinInProof j, mul_zero, Finset.sum_const_zero]
  set D₀ := s * G^[25] s + 1 with hFactorialIdentity
  let T := Fin (G (G^[24] s)) × Fin D₀ × Set.range t
  let FinrankCondition : T → (Fin m → ι) → MvPolynomial Λ ℤ := fun q γ =>
    X (q.2.2 : Λ) ^ (D₀ - q.2.1) * weightedHomogeneousComponent wt q.2.1 (c q.1 γ)
  let eT := Fintype.equivFin T
  let V : Fin (Fintype.card T) → (Fin m → ι) → MvPolynomial Λ ℤ := fun j => FinrankCondition (eT.symm j)
  have hAlgebraMapEqBy_77 : ∀ j, UnivSupCondition_2 R y m fun γ => algebraMap R K (aeval w (V j γ)) := by
    intro j
    have := (aevalGt_8 hw σ algebraMapInProof_169 powersInProof (hAevalEqBy_24 (eT.symm j).1) (eT.symm j).2.1).algebraMapInProof_6
      (x (eT.symm j).2.2 ^ (D₀ - (eT.symm j).2.1))
    simpa [hx, V, FinrankCondition] using this
  have hdec : ∀ j γ, aeval x (c j γ) = ∑ d' : Fin D₀, aeval x (weightedHomogeneousComponent wt d' (c j γ)) := by
    intro j γ
    rw [← map_sum, Fin.sum_univ_eq_sum_range (fun d => weightedHomogeneousComponent wt d (c j γ)) D₀,
      rangeEqP _ fun a ha => ?_]
    have := finsuppLeTotalDegree hwt ha
    have h2 := Nat.mul_le_mul_left s (hUnivEqBy_2 j γ).1
    omega
  have hD0 : ∀ i, D i ≠ 0 := by
    intro i h0
    have := congrArg (algebraMap R K) (hD i)
    rw [h0, map_zero, map_mul, map_natCast, hx] at this
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => hH0 i (hinj (by rw [h, map_zero]))
    exact mul_ne_zero (by exact_mod_cast inlInr.ne') hHK this.symm
  have hgen : ∀ i, ∀ a : (Fin m → ι) → localizationAwayMap K (D i), (∀ b : (Fin m → ι) → localizationAwayMap K (D i),
      ∑ γ, (b γ : K) * depInProof_12 y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
      ∃ z : Fin (Fintype.card T) → localizationAwayMap K (D i), ∀ γ,
        (a γ : K) = ∑ j, (z j : K) * algebraMap R K (aeval w (V j γ)) := by
    intro i a ha
    have algebraMapInProof_152 : algebraMap R K (D i) = (N : K) * aeval x (H i) := by rw [hD, map_mul, map_natCast, hx]
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => hH0 i (hinj (by rw [h, map_zero]))
    have extInProof_15 : (N : K) ≠ 0 := by exact_mod_cast inlInr.ne'
    have hHahnSeriesIdentity_2 : (algebraMap R K (D i))⁻¹ ∈ localizationAwayMap K (D i) := Algebra.subset_adjoin rfl
    have hSubringIdentity_4 : (N : K)⁻¹ ∈ localizationAwayMap K (D i) := by
      have e : (N : K)⁻¹ = aeval x (H i) * (algebraMap R K (D i))⁻¹ := by
        rw [algebraMapInProof_152]; field_simp
      rw [e, ← hx]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hHahnSeriesIdentity_2
    have hAevalEqBy_6 : (aeval x (H i))⁻¹ ∈ localizationAwayMap K (D i) := by
      have e : (aeval x (H i))⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
        rw [algebraMapInProof_152]; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ N) hHahnSeriesIdentity_2
    have hle : ∀ z ∈ subringInProof_59 N x, z ∈ localizationAwayMap K (D i) := by
      intro z hz
      refine (Subring.closure_le (t := (localizationAwayMap K (D i)).toSubring)).2 ?_ hz
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact hSubringIdentity_4
      · exact Subalgebra.algebraMap_mem _ (w l)
    have hcoe : ∀ r : R, ((algebraMap R (localizationAwayMap K (D i)) r : localizationAwayMap K (D i)) : K) = algebraMap R K r := fun r => rfl
    have h1 : ∀ k, ∑ γ, (a γ : K) * v₂ (γ, k) = 0 := by
      intro k
      have := ha (fun γ => algebraMap R _ (aeval w (b₁ k γ))) (by
        simp only [hcoe, hx]
        exact hWeightedHomogeneousComponent_4 k ())
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcoe, hx, mul_comm]
    obtain ⟨e, r, hr⟩ := algebraMapIdentity_278 hinj (hD0 i) a
    have ha' : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) ∈ subringInProof_59 N x := fun γ =>
      mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) e) (hR N (r γ))
    have hvalImpl : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) = aeval x (H i) ^ e * a γ := fun γ => by
      rw [hr, algebraMapInProof_152, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ extInProof_15, one_pow, one_mul]
    obtain ⟨z, hz⟩ := hGenEqBy_3 N inlInr.ne' (by rw [it 24]; exact hN) (fun γ => ⟨_, ha' γ⟩) (fun k => by
      simp only [hvalImpl]
      simp_rw [mul_assoc, ← Finset.mul_sum, h1 k, mul_zero])
    have hspan' : Ideal.span (Set.range fun l : Set.range t => algebraMap R (localizationAwayMap K (D i)) (w l)) = ⊤ := by
      rw [← hspanImpl i]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨_, a₀, rfl⟩, rfl⟩
        exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩
        exact ⟨⟨_, a₀, rfl⟩, rfl⟩
    choose u hu using fun d' : Fin D₀ => sumEqOne_11 _ hspan' (D₀ - d')
    have hu' : ∀ d' : Fin D₀, ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') = 1 := fun d' => by
      simpa using congrArg Subtype.val (hu d')
    let hGt_47 : T → localizationAwayMap K (D i) := fun q =>
      (⟨_, hAevalEqBy_6⟩ : localizationAwayMap K (D i)) ^ e * ⟨z q.1, hle _ (z q.1).2⟩ * u q.2.1 q.2.2
    refine ⟨fun j => hGt_47 (eT.symm j), fun γ => ?_⟩
    have key : (a γ : K) = (aeval x (H i))⁻¹ ^ e * ∑ j, (z j : K) * ∑ d' : Fin D₀,
        aeval x (weightedHomogeneousComponent wt d' (c j γ)) * ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') := by
      simp_rw [hu', mul_one, ← hdec, ← hz γ]
      change _ = _ * ((N : K)⁻¹ ^ e * algebraMap R K (r γ))
      rw [hvalImpl, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHK, one_pow, one_mul]
    calc (a γ : K) = _ := key
      _ = ∑ q : Fin (G (G^[24] s)) × Fin D₀ × Set.range t, (hGt_47 q : K) * algebraMap R K (aeval w (FinrankCondition q γ)) := by
        simp only [hx, FinrankCondition, hGt_47]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [map_mul, map_pow, aeval_X]
        ring
      _ = _ := (Equiv.sum_comp eT.symm _).symm
  choose l hl hsplit using fun i => by
    haveI := hp i
    exact iteratedPreimageEqSum_2 hinj (hD0 i) (fun j γ => aeval w (V j γ)) hAlgebraMapEqBy_77 (hgen i)
  have hPowEqBy_290 : D₀ ≤ G^[27] s := by
    have h1 : s * G^[25] s ≤ G^[26] s := hG.mulLeMax (hs 25) le_rfl
    have h2 : 1 ≤ G^[26] s := by have := hG.addLeMax 26 s; omega
    exact hG.add_memInProof h1 h2
  have hcardTImpl : Fintype.card T ≤ G^[29] s := by
    have hθ : Fintype.card (Set.range t) ≤ s :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hLatticeIff
    show Fintype.card (Fin (G (G^[24] s)) × Fin D₀ × Set.range t) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [it 24]
    have h3 : D₀ * Fintype.card (Set.range t) ≤ G^[28] s := hG.mulLeMax hPowEqBy_290 (hθ.trans (hs 27))
    exact hG.mulLeMax (hG.powLeSize (by norm_num) le_rfl) h3
  refine ⟨Fintype.card T, D₀, V, l, up hcardTImpl (by norm_num), up hPowEqBy_290 (by norm_num), fun j γ => ⟨?_, ?_⟩, hl,
    hsplit⟩
  · have hBoundedDegreeIdentity := (boundedDegree_2 Λ Λ 1 1 (X ((eT.symm j).2.2 : Λ)) 0).2.2.2.2.2.2.2.1
      ((boundedDegree_2 Λ Λ 1 1 0 0).2.2.1 _) (D₀ - (eT.symm j).2.1)
    have hmul := (boundedDegree_2 Λ Λ ((D₀ - (eT.symm j).2.1) * 1) (G^[25] s) (X ((eT.symm j).2.2 : Λ) ^
      (D₀ - (eT.symm j).2.1))
      (weightedHomogeneousComponent wt (eT.symm j).2.1 (c (eT.symm j).1 γ))).2.2.2.2.2.2.1 hBoundedDegreeIdentity
      (boundedDegreeWeightedHomogeneous_3 (wt := wt) (hUnivEqBy_2 (eT.symm j).1 γ) (eT.symm j).2.1)
    refine boundedDegree_15 ?_ hmul
    have h4 : (D₀ - (eT.symm j).2.1) * 1 ≤ G^[27] s := by rw [mul_one]; exact (Nat.sub_le _ _).trans hPowEqBy_290
    exact up (hG.add_memInProof h4 (hG.powLeSize (by norm_num) le_rfl)) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := (eT.symm j).2.2.2
    have hX := ((isWeightedHomogeneous_X (R := ℤ) wt ((eT.symm j).2.2 : Λ)).pow (D₀ - (eT.symm j).2.1)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous ((eT.symm j).2.1 : ℕ) (c (eT.symm j).1 γ))
    convert hX using 1
    rw [← ha₀, ht, smul_eq_mul, mul_one]
    have := (eT.symm j).2.1.2
    omega

end Arithmetic.AbelianHeights.SizedThetaPresentations
