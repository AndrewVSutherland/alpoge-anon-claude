module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma isRegularOn {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm k K n m}
    (hω : IsRegularOn k n m S ω) : IsRegularOn k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private lemma isRegularOnInclusion_2 {n m : ℕ} {S : Set K} {ω : PluriForm k K n m}
    (hω : IsRegularOn k n m S ω) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ IsRegularOn k n m (G : Set K) ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  refine ⟨Finset.univ.image c ∪
    Finset.univ.image (fun p : Fin t × Fin m × Fin n => z p.1 p.2.1 p.2.2), ?_, t, c, z, ?_, ?_,
    rfl⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      exact hc a
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hz _ _ _
  · intro a
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · intro a e i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, e, i), Finset.mem_univ _, rfl⟩)

private lemma isRegularOnInclusion {n m r : ℕ} {S : Set K}
    {ω : Fin r → PluriForm k K n m} (hω : ∀ i, IsRegularOn k n m S (ω i)) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ ∀ i, IsRegularOn k n m (G : Set K) (ω i) := by
  classical
  choose G hBallMembership_3 hG using fun i => isRegularOnInclusion_2 (hω i)
  refine ⟨Finset.univ.biUnion G, ?_, fun i => isRegularOn ?_ (hG i)⟩
  · intro y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    exact hBallMembership_3 i hi
  · intro y hy
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩

private def valuationSubringInProof_101 {ι : Type} (U : Ultrafilter ι) (O : ι → ValuationSubring K) :
    ValuationSubring K where
  carrier := {y | ∀ᶠ j in (U : Filter ι), y ∈ O j}
  mul_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun j => (O j).one_mem
  add_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun j => (O j).zero_mem
  neg_mem' := by
    intro a ha
    exact Filter.Eventually.mono ha fun j h => neg_mem h
  mem_or_inv_mem' := fun y =>
    (Ultrafilter.eventually_or (f := U)).mp
      (Filter.Eventually.of_forall fun j => (O j).mem_or_inv_mem y)

private lemma existsValuationSubringAlgebraMap_3 (P : Finset K → Prop)
    (hP : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      ∃ G, P G ∧ (G : Set K) ⊆ O) :
    ∃ F : Finset (Finset K), (∀ G ∈ F, P G) ∧ ∀ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) → ∃ G ∈ F, (G : Set K) ⊆ O := by
  classical
  by_contra hNeInProof
  have key : ∀ F : Finset (Finset K), ∃ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) ∧ ∀ G ∈ F, P G → ¬ (G : Set K) ⊆ O := by
    intro F
    by_contra h
    push Not at h
    refine hNeInProof ⟨F.filter P, fun G hG => (Finset.mem_filter.mp hG).2, fun O hO => ?_⟩
    obtain ⟨G, errInProof_15, hPG, setInProof_4⟩ := h O hO
    exact ⟨G, Finset.mem_filter.mpr ⟨errInProof_15, hPG⟩, setInProof_4⟩
  choose O epInProof_3 hO using key
  let U : Ultrafilter (Finset (Finset K)) := Ultrafilter.of Filter.atTop
  let L : ValuationSubring K := valuationSubringInProof_101 U O
  obtain ⟨G, hPG, logMax_19⟩ := hP L fun a => Filter.Eventually.of_forall fun F => epInProof_3 F a
  have h1 : ∀ᶠ F in (U : Filter (Finset (Finset K))), (G : Set K) ⊆ O F := by
    have h : ∀ y ∈ G, ∀ᶠ F in (U : Filter (Finset (Finset K))), y ∈ O F := fun y hy => logMax_19 hy
    exact ((Filter.eventually_all_finset G).mpr h).mono fun F hF y hy => hF y hy
  have h2 : ∀ᶠ F in (U : Filter (Finset (Finset K))), G ∈ F :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {G}).mono fun F hF => hF (Finset.mem_singleton_self G))
  obtain ⟨F, hF1Impl, hMap_2⟩ := (h1.and h2).exists
  exact hO F G hMap_2 hPG hF1Impl

private noncomputable def testBitInProof {N : ℕ} (g : Fin N → K) (b : ℕ) : K :=
  ∏ j : Fin N, if b.testBit j then g j else 1

private lemma testBitEqOne {N : ℕ} (g : Fin N → K) : testBitInProof g 0 = 1 := by
  simp [testBitInProof]

private lemma testBitIdentity {N : ℕ} (g : Fin N → K) (j : Fin N) :
    testBitInProof g (2 ^ (j : ℕ)) = g j := by
  simp [testBitInProof, Nat.testBit_two_pow, Fin.val_inj]

private lemma testBitNeZero {N : ℕ} {g : Fin N → K} (hg : ∀ j, g j ≠ 0) (b : ℕ) :
    testBitInProof g b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact hg j
  · exact one_ne_zero

private lemma testBitIdentity_2 {N : ℕ} (g : Fin N → K) (b : ℕ) (j : Fin N) :
    testBitInProof g (b ^^^ 2 ^ (j : ℕ)) * (if b.testBit j then g j else 1) =
      testBitInProof g b * (if b.testBit j then 1 else g j) := by
  unfold testBitInProof
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin N => if b.testBit i then g i else 1)
      (Finset.mem_univ j)]
  have hrestImpl : ∏ i ∈ Finset.univ.erase j, (if (b ^^^ 2 ^ (j : ℕ)).testBit i then g i else 1) =
      ∏ i ∈ Finset.univ.erase j, (if b.testBit i then g i else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hi (Fin.ext h.symm)
    simp [Nat.testBit_xor, hij]
  rw [hrestImpl]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]
  cases b.testBit j <;> simp <;> ring

private lemma bLtPow {N b : ℕ} (h : b < 2 ^ N) : b < 2 ^ N - 1 + 1 := by
  have := Nat.one_le_two_pow (n := N)
  omega

private noncomputable def topFormModel_3 (Y : Model k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) : Model k K where
  M := 2 ^ N - 1
  x := fun b => testBitInProof g b
  x_zero := testBitEqOne g
  x_ne := fun b => testBitNeZero hg b
  adjoin_x := by
    refine top_le_iff.mp (Y.adjoin_x ▸ IntermediateField.adjoin.mono _ _ _ ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hY i
    rw [← hj]
    refine ⟨⟨2 ^ (j : ℕ), bLtPow (Nat.pow_lt_pow_right (by norm_num) j.2)⟩,
      ?_⟩
    exact testBitIdentity g j

private lemma testBitMemChart (Y : Model k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1)) (j : Fin N) :
    (if (b : ℕ).testBit j then (g j)⁻¹ else g j) ∈ (topFormModel_3 Y g hg hY).chartImpl b := by
  have hb : (b : ℕ) < 2 ^ N := by have := b.2; have := Nat.one_le_two_pow (n := N); omega
  let b' : Fin (2 ^ N - 1 + 1) := ⟨(b : ℕ) ^^^ 2 ^ (j : ℕ), bLtPow
    (Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) j.2))⟩
  have hmem : testBitInProof g b' / testBitInProof g b ∈ (topFormModel_3 Y g hg hY).chartImpl b :=
    Algebra.subset_adjoin ⟨b', rfl⟩
  have hx := testBitIdentity_2 g b j
  have h0 := testBitNeZero hg b
  have h0Impl := testBitNeZero hg b'
  split_ifs at hx ⊢ with primeInProof_33
  · rw [mul_one] at hx
    rw [← hx, div_mul_cancel_left₀ h0Impl] at hmem
    exact hmem
  · rw [mul_one] at hx
    rw [hx, mul_div_cancel_left₀ _ h0] at hmem
    exact hmem

private lemma localRingInclusion_4 (Y : Model k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1))
    (q : PrimeSpectrum ((topFormModel_3 Y g hg hY).chartImpl b)) (O : ValuationSubring K)
    (hq : ∀ a : (topFormModel_3 Y g hg hY).chartImpl b, a ∈ q.asIdeal → (a : K) ∈ O.nonunits)
    (G : Finset K) (hG : ∀ y ∈ G, y ≠ 0 → ∃ j, g j = y) (setInProof_4 : (G : Set K) ⊆ O) :
    (G : Set K) ⊆ (topFormModel_3 Y g hg hY).localRingImpl b q := by
  have honeImpl : (1 : (topFormModel_3 Y g hg hY).chartImpl b) ∉ q.asIdeal :=
    (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨1, honeImpl, by simp [hy0]⟩
  obtain ⟨j, rfl⟩ := hG y (Finset.mem_coe.mp hy) hy0
  have hc := testBitMemChart Y g hg hY b j
  split_ifs at hc with primeInProof_33
  · refine ⟨⟨(g j)⁻¹, hc⟩, fun hmem => ?_, ?_⟩
    · rcases (ValuationSubring.inv_mem_nonunits_iff (A := O)).mp (hq _ hmem) with h | h
      · exact hg j h
      · exact h (setInProof_4 hy)
    · change (g j)⁻¹ * g j ∈ (topFormModel_3 Y g hg hY).chartImpl b
      rw [inv_mul_cancel₀ (hg j)]
      exact one_mem _
  · exact ⟨1, honeImpl, by simpa using hc⟩

theorem isRegularOnBiUnion : PluriFormModelCondition := by
  intro k K _ _ _ n m r ω ⟨Y⟩ hω
  classical
  obtain ⟨F, hFPImpl, hProductMap⟩ := existsValuationSubringAlgebraMap_3 (k := k)
    (fun G : Finset K => ∀ i, IsRegularOn k n m (G : Set K) (ω i)) fun O hO => by
      obtain ⟨G, setInProof_4, hG⟩ := isRegularOnInclusion fun i => hω i O hO
      exact ⟨G, hG, setInProof_4⟩
  let T : Finset K := (F.biUnion id ∪ Finset.univ.image Y.x).filter (· ≠ 0)
  let g : Fin T.card → K := fun j => (T.equivFin.symm j : K)
  have hg : ∀ j, g j ≠ 0 := fun j => (Finset.mem_filter.mp (T.equivFin.symm j).2).2
  have hT : ∀ y ∈ T, ∃ j, g j = y := fun y hy => ⟨T.equivFin ⟨y, hy⟩, by simp [g]⟩
  have hY : ∀ i, ∃ j, g j = Y.x i := fun i => hT _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Y.x_ne i⟩)
  refine ⟨topFormModel_3 Y g hg hY, fun i b q => ?_⟩
  obtain ⟨O, hAO, hPolynomialIdentity_4⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := ((topFormModel_3 Y g hg hY).chartImpl b).toSubring) q.asIdeal q.isPrime.ne_top
  obtain ⟨G, errInProof_15, setInProof_4⟩ :=
    hProductMap O fun a => hAO (((topFormModel_3 Y g hg hY).chartImpl b).algebraMap_mem a)
  refine isRegularOn (localRingInclusion_4 Y g hg hY b q O
    (fun a ha => hPolynomialIdentity_4 ⟨a, ha, rfl⟩) G (fun y hy hy0 => hT y (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G, errInProof_15, hy⟩), hy0⟩)) setInProof_4) (hFPImpl G errInProof_15 i)

end Arithmetic.V.SchemeSetting
