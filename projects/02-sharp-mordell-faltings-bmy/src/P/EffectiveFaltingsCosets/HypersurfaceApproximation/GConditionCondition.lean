module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.ExpBound
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.XMemS
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.FinitePlaceBound
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DepIndep

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace GConditionCondition_4
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

section PairFilterLogUpdateCommData
variable {τ R : Type} [CommRing R] {y : τ → R}

theorem algOfSize_4 {x : R} {a b : ℕ} (h : a ≤ b) (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem algOfSize_2 {s : ℕ} (hs : 1 ≤ s) : AlgOfSize s y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]; exact hs
  · rw [support_X]; simpa using Nat.one_le_two_pow

end PairFilterLogUpdateCommData

section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem pointEq {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := dif_pos h

theorem valueEqZero_2 : z.val 0 = 0 := by rw [pointEq z (zero_mem _)]; exact map_zero z.φ

theorem valuationEqOne : z.val 1 = 1 := by rw [pointEq z (one_mem _)]; exact map_one z.φ

theorem addNePadicValRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (add_mem ha hb), ← map_add]; rfl

theorem algebraMapInProof_2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (mul_mem ha hb), ← map_mul]; rfl

theorem eqOrNeInvZeroEq {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [inv_zero, valueEqZero_2, inv_zero]
  · have h : z.val a * z.val a⁻¹ = 1 := by rw [← algebraMapInProof_2 z ha ha', mul_inv_cancel₀ h0, valuationEqOne]
    exact (inv_eq_of_mul_eq_one_right h).symm

end Values

theorem addEqOne_19 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w (1 + x) = 1 := by
  apply le_antisymm
  · exact (w.add_le 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  · by_contra h
    push_neg at h
    have h' := w.add_le (1 + x) (-x)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h'
    exact absurd h' (not_le.2 (max_lt h hx))

section ContainsSpecialLinearTopCondition
variable {K F : Type} [Field K] [Field F] [NumberField F] (z : Arithmetic.V.PointImpl K F) (w : FinitePlace F)

open Classical in
def gConditionCondition_2 (u : K) : K := if w (z.val u) ≤ 1 then u else u⁻¹

open Classical in
def gConditionCondition (v : K) : K := if w (z.val v) = 1 then v else 1 + v

theorem unfoldEqInProof_69 (u : K) : gConditionCondition_2 z w u = u ∨ gConditionCondition_2 z w u = u⁻¹ := by
  unfold gConditionCondition_2; split_ifs <;> simp

theorem addIdentity_1149 (v : K) : gConditionCondition z w v = v ∨ gConditionCondition z w v = 1 + v := by
  unfold gConditionCondition; split_ifs <;> simp

theorem oneBound_330 {u : K} (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A) : w (z.val (gConditionCondition_2 z w u)) ≤ 1 := by
  unfold gConditionCondition_2
  split_ifs with h
  · exact h
  · rw [eqOrNeInvZeroEq z hu hu', map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem oneIdentity_226 {v : K} (hvImpl : v ∈ z.A) (h : w (z.val v) ≤ 1) : w (z.val (gConditionCondition z w v)) = 1 := by
  unfold gConditionCondition
  split_ifs with h1
  · exact h1
  · rw [addNePadicValRat z (one_mem _) hvImpl, valuationEqOne]; exact addEqOne_19 w (lt_of_le_of_ne h h1)

theorem unfoldEqInProof_62 {k : Type} [Field k] [Algebra k K] (D : Derivation k K K) (v : K) :
    D (gConditionCondition z w v) = D v := by
  unfold gConditionCondition; split_ifs <;> simp

end ContainsSpecialLinearTopCondition

section Data
variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem hqPowLePowRight (hΦ : Φ.GenCardCondition g c U T) {g' : ℕ} (h : g ≤ g') : Φ.GenCardCondition g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => algOfSize_4 h (h6Impl j),
    fun l => ⟨algOfSize_4 h (h7 l).1, fun i => algOfSize_4 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, hq'⟩ := h3 a b l
  exact ⟨q, ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hq'⟩

theorem addBound_6 (hΦ : Φ.GenCardCondition g c U T) : Φ.n ≤ ω.g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra hNeInProof
    have h1 := ha i i
    have h2 := ha i j
    rw [← hij, if_neg hNeInProof] at h2
    rw [h2, if_pos rfl] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective a hinj

theorem cardBound_42 (hΦ : Φ.GenCardCondition g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU := U.card_le_univ
  have hT := T.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at *
  omega

theorem algebraMapMemGen_3 (hc : gen c = ⊤) (a : k) :
    algebraMap k K a ∈ gen (fun j => algebraMap k K (c j)) := by
  have h : algebraMap k K a ∈ (gen c).map (algebraMap k K).toRatAlgHom :=
    (IntermediateField.mem_map _).2 ⟨a, by rw [hc]; trivial, rfl⟩
  rw [gen, IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h

end Data

end GConditionCondition_4

open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

open GConditionCondition_4 in
theorem hderivLiftHcard_2 : GConditionCondition_4 := by
  intro G G' hJImpl hT hP hderivLift hUBound_4 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ hcard tendstoAtTop_25 hcodim
    F _ _ z hz V hV
  classical
  have hG : ValuationCondition G := hJImpl.1
  let E : FieldCharZeroCharZeroQuotData := AlgebraMapCondition_3.depIndep hΦ
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := hT.1.1
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  have ofSymmApply : SizeCalculus.DerivationFamCondition G := hT.1.2.2.2.2.2.2.2.1
  have diteEqLeftOfEqTrue : NumberFieldQuotOfSizeCondition G := hT.2.2.2.2.2.1
  have hCardLeG := cardBound_42 hΦ
  have hg1 : 1 ≤ g := by have := hΦ.2.1; omega
  have hγ : Fintype.card γ ≤ g := by have := hΦ.2.1; omega
  have hn : Φ.n ≤ g := by have := hΦ.2.1; have := addBound_6 hΦ; omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have it : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hPowEqPowBound_49 : ∀ {i}, i ≤ 12 → G^[i] g ≤ G' g := fun hi => powBoundInProof_38 hJImpl (by omega) g
  have genBound_6 : ∀ i, g ≤ G^[i] g := fun i => (addLeMax hG g i).trans' (by omega)
  have mono : ∀ {i j}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => powBoundInProof_6 hG g h
  have hinv : ∀ {s : ℕ} {a : K}, AlgOfSize s (depInProof_14 c U ξ T) a → AlgOfSize (G s) (depInProof_14 c U ξ T) a⁻¹ :=
    fun ha => (phiInProof_4 E _ _ _ ha ha).2.2.2.1
  have hmul : ∀ {s : ℕ} {a a' : K}, AlgOfSize s (depInProof_14 c U ξ T) a → AlgOfSize s (depInProof_14 c U ξ T) a' →
      AlgOfSize (G s) (depInProof_14 c U ξ T) (a * a') := fun ha ha' => (phiInProof_4 E _ _ _ ha ha').2.1
  have haddImpl : ∀ {s : ℕ} {a a' : K}, AlgOfSize s (depInProof_14 c U ξ T) a → AlgOfSize s (depInProof_14 c U ξ T) a' →
      AlgOfSize (G s) (depInProof_14 c U ξ T) (a + a') := fun ha ha' => (phiInProof_4 E _ _ _ ha ha').1
  have honeImpl : ∀ {s : ℕ}, 1 ≤ s → AlgOfSize (G s) (depInProof_14 c U ξ T) 1 := fun hs => by
    have := (phiInProof_4 E _ _ _ (algOfSize_2 hs) (algOfSize_2 hs)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at this
    exact this
  have hderiv : ∀ {s : ℕ}, g ≤ s → ∀ (i : Fin Φ.n) {v : K}, AlgOfSize s (depInProof_14 c U ξ T) v →
      AlgOfSize (G s) (depInProof_14 c U ξ T) (Φ.D i v) := by
    intro s hs i v hvImpl
    refine ofSymmApply E s ((Φ.D i).restrictScalars ℚ) v ⟨hCardLeG.trans hs, hCardLeG.trans hs, ?_⟩ hvImpl
    rintro (⟨j, hj⟩ | ⟨l, hl⟩)
    · show AlgOfSize s (depInProof_14 c U ξ T) (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]; exact algOfSize_2 (hg1.trans hs)
    · show AlgOfSize s (depInProof_14 c U ξ T) (Φ.D i (ξ l))
      exact algOfSize_4 hs ((hΦ.2.2.2.2.2.2 l).2 i)
  have hmem : ∀ {i : ℕ} {a : K}, i ≤ 12 → AlgOfSize (G^[i] g) (depInProof_14 c U ξ T) a → a ∈ z.A :=
    fun hi ha => (hz _ (algOfSize_4 (hPowEqPowBound_49 hi) ha)).1
  let t : ι' → K := fun i => aeval (fun l => ξ l / ξ b) (τ i)
  have hxs : ∀ l, AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (ξ l / ξ b) := by
    intro l
    rw [div_eq_mul_inv, ← it 1]
    exact hmul (algOfSize_4 (genBound_6 1) (hΦ.2.2.2.2.2.2 l).1) (hinv (hΦ.2.2.2.2.2.2 b).1)
  have htsImpl : ∀ i, AlgOfSize g (depInProof_14 c U ξ T) (t i) := tendstoAtTop_25
  have hAlgOfSizeIdentity_25 : ∀ i, AlgOfSize (G g) (depInProof_14 c U ξ T) (t i)⁻¹ := fun i => hinv (htsImpl i)
  have hqs : ∀ i i0, AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (t i / t i0) := fun i i0 => by
    rw [div_eq_mul_inv]; exact hmul (algOfSize_4 (genBound_6 1) (htsImpl i)) (hAlgOfSizeIdentity_25 i0)
  have ht : ∀ i, t i ∈ z.A := fun i => hmem (i := 0) (by omega) (htsImpl i)
  have hti : ∀ i, (t i)⁻¹ ∈ z.A := fun i => hmem (i := 1) (by omega) (hAlgOfSizeIdentity_25 i)
  obtain ⟨S0, hDep_10, hS0⟩ := RootsCountTheory.xMemS hG (depInProof_14 c U ξ T) hΦ.2.2.2.2.1 (G g)
    (hCardLeG.trans (bStrictBound_2 hG g).le)
  let S' := S0.filter fun u => AlgOfSize (G g) (depInProof_14 c U ξ T) u
  have hFilterEqBy_5 : S'.card ≤ G^[4] g := (Finset.card_filter_le _ _).trans hDep_10
  have hus : ∀ p : S', AlgOfSize (G g) (depInProof_14 c U ξ T) p.1 := fun p => (Finset.mem_filter.1 p.2).2
  have hps : ∀ w (p : S'), AlgOfSize (G^[2] g) (depInProof_14 c U ξ T) (gConditionCondition_2 z w p.1) := fun w p => by
    rcases unfoldEqInProof_69 z w p.1 with h | h <;> rw [h]
    · exact algOfSize_4 (mono (by omega : 1 ≤ 2)) (hus p)
    · exact hinv (hus p)
  have hss : ∀ w (p : S'), AlgOfSize (G^[4] g) (depInProof_14 c U ξ T) (gConditionCondition z w (gConditionCondition_2 z w p.1)) :=
    fun w p => by
    rcases addIdentity_1149 z w (gConditionCondition_2 z w p.1) with h | h <;> rw [h]
    · exact algOfSize_4 (mono (by omega : 2 ≤ 4)) (hps w p)
    · rw [← it 3]
      refine haddImpl ?_ (algOfSize_4 (mono (by omega : 2 ≤ 3)) (hps w p))
      rw [← it 2]; exact honeImpl (le_trans hg1 (genBound_6 2))
  have hds : ∀ w (p : S') (i : Fin Φ.n), AlgOfSize (G^[3] g) (depInProof_14 c U ξ T) (Φ.D i (gConditionCondition_2 z w p.1)) :=
    fun w p i => by rw [← it 2]; exact hderiv (genBound_6 2) i (hps w p)
  have hpmImpl : ∀ p : S', p.1 ∈ z.A ∧ p.1⁻¹ ∈ z.A := fun p =>
    ⟨hmem (i := 1) (by omega) (hus p), hmem (i := 2) (by omega) (by rw [← it 1]; exact hinv (hus p))⟩
  have hvm : ∀ w (p : S'), gConditionCondition_2 z w p.1 ∈ z.A := fun w p => hmem (i := 2) (by omega) (hps w p)
  have hsmImpl : ∀ w (p : S'), gConditionCondition z w (gConditionCondition_2 z w p.1) ∈ z.A ∧
      (gConditionCondition z w (gConditionCondition_2 z w p.1))⁻¹ ∈ z.A := fun w p =>
    ⟨hmem (i := 4) (by omega) (hss w p), hmem (i := 5) (by omega) (by rw [← it 4]; exact hinv (hss w p))⟩
  have hdm : ∀ w (p : S') (i : Fin Φ.n), Φ.D i (gConditionCondition_2 z w p.1) ∈ z.A :=
    fun w p i => hmem (i := 3) (by omega) (hds w p i)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (g + 1) * G (G^[6] g) := ⟨_, rfl⟩
  have hPowEqBy_524 : g2 ≤ G^[8] g := by
    rw [hg2]; exact (addLeMax_3 hG ((addLeMax hG g 7).trans' (by omega) : g + 1 ≤ G^[7] g) (it 6).le).2
  have hPowEqBy_755 : G^[4] g ≤ g2 := by
    rw [hg2, it 6]
    exact (mono (by omega : 4 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by omega))
  let castGt : Option {β : K × Fin Φ.n // AlgOfSize g2 (depInProof_14 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → F :=
    fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  let isUnitMemMaximalIdeal : Option {β : K × Fin Φ.n // AlgOfSize g2 (depInProof_14 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → Unit → F :=
    fun β _ => β.elim 1 fun β => z.val β.1.1
  let cand : FinitePlace F → S' × Fin Φ.n →
      Option {β : K × Fin Φ.n // AlgOfSize g2 (depInProof_14 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} := fun w p =>
    if h : AlgOfSize g2 (depInProof_14 c U ξ T) (gConditionCondition z w (gConditionCondition_2 z w p.1.1)) ∧
        Φ.D p.2 (gConditionCondition z w (gConditionCondition_2 z w p.1.1)) ≠ 0 then
      some ⟨(gConditionCondition z w (gConditionCondition_2 z w p.1.1), p.2), h⟩ else none
  let finitePlaceInsert : FinitePlace F → Finset _ := fun w => insert none (Finset.univ.image (cand w))
  have hCardEqFinrank_2 : ∀ w, ∃ β ∈ finitePlaceInsert w, ∀ β' ∈ finitePlaceInsert w, w (castGt β') ≤ w (castGt β) := fun w =>
    Finset.exists_max_image (finitePlaceInsert w) (fun β => w (castGt β)) ⟨none, Finset.mem_insert_self _ _⟩
  choose hbmaxInProof hbmaxInProof_2 hbmax using hCardEqFinrank_2
  let μ : FinitePlace F → ℝ := fun w => w (castGt (hbmaxInProof w))
  have hμ1 : ∀ w, 1 ≤ μ w := fun w => by
    have := hbmax w none (Finset.mem_insert_self _ _)
    simpa [castGt] using this
  have hMulEqLeMulOfPosLeft : ∀ w (p : S' × Fin Φ.n), w (z.val (Φ.D p.2 (gConditionCondition_2 z w p.1.1))) ≤ μ w := by
    intro w p
    by_cases hD0 : Φ.D p.2 (gConditionCondition_2 z w p.1.1) = 0
    · rw [hD0, valueEqZero_2, map_zero]; exact zero_le_one.trans (hμ1 w)
    have hDv : Φ.D p.2 (gConditionCondition z w (gConditionCondition_2 z w p.1.1)) ≠ 0 := by rw [unfoldEqInProof_62]; exact hD0
    have heightLeFinrank : AlgOfSize g2 (depInProof_14 c U ξ T) (gConditionCondition z w (gConditionCondition_2 z w p.1.1)) :=
      algOfSize_4 hPowEqBy_755 (hss w p.1)
    have hc : cand w p = some ⟨(gConditionCondition z w (gConditionCondition_2 z w p.1.1), p.2), heightLeFinrank, hDv⟩ := dif_pos ⟨heightLeFinrank, hDv⟩
    have hm : cand w p ∈ finitePlaceInsert w := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have h := hbmax w _ hm
    rw [hc] at h
    refine le_trans (le_of_eq ?_) h
    show w (z.val (Φ.D p.2 (gConditionCondition_2 z w p.1.1))) =
      w (z.val (Φ.D p.2 (gConditionCondition z w (gConditionCondition_2 z w p.1.1)) / gConditionCondition z w (gConditionCondition_2 z w p.1.1)))
    rw [unfoldEqInProof_62, div_eq_mul_inv, algebraMapInProof_2 z (hdm w p.1 p.2) (hsmImpl w p.1).2, eqOrNeInvZeroEq z (hsmImpl w p.1).1 (hsmImpl w p.1).2,
      map_mul, map_inv₀, oneIdentity_226 z w (hvm w p.1)
        (oneBound_330 z w (hpmImpl p.1).1 (hpmImpl p.1).2), inv_one, mul_one]
  have hunit : ∀ w, ∀ β ∈ finitePlaceInsert w, ∀ i, w (isUnitMemMaximalIdeal β i) = 1 := by
    intro w β hβ i
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · simp [isUnitMemMaximalIdeal]
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hβ
    simp only [cand]
    split_ifs
    · exact oneIdentity_226 z w (hvm w p.1) (oneBound_330 z w (hpmImpl p.1).1 (hpmImpl p.1).2)
    · simp [isUnitMemMaximalIdeal]
  let logMax_2 : FinitePlace F → Option {β : K × Fin Φ.n // AlgOfSize g2 (depInProof_14 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} :=
    fun w => if w ∈ V then hbmaxInProof w else none
  have hframe : Arithmetic.V.infinitePlaceMult castGt isUnitMemMaximalIdeal (fun _ => none) logMax_2 = ∑ w ∈ V, Real.log (μ w) := by
    unfold Arithmetic.V.infinitePlaceMult
    have h0 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (castGt none)) = 0 := by simp [castGt]
    rw [h0, zero_add, finsum_eq_sum_of_support_subset _ (s := V) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp only [logMax_2, if_pos hw]
      rw [if_neg, sub_zero]
      push_neg
      exact hunit w (hbmaxInProof w) (hbmaxInProof_2 w)
    · intro w hw
      by_contra hwV
      have hV' : w ∉ V := fun h => hwV (Finset.mem_coe.2 h)
      apply hw
      simp [logMax_2, hV', castGt, isUnitMemMaximalIdeal]
  have hDepIdentity_19 : TendstoHeightPushCondition (G g2) (depInProof_14 c U ξ T) z := fun a ha =>
    hz a (algOfSize_4 ((hG.1 hPowEqBy_524).trans ((it 8).le.trans (hPowEqPowBound_49 (by omega)))) ha)
  have hSubmoduleSpan : ∑ w ∈ V, Real.log (μ w) ≤
      ω.logHeightFinrank_6 G g2 (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l) := by
    rw [← hframe]
    exact hderivLift g2 γ k c r ι ρ hρ ω K o ξ Φ U T (hqPowLePowRight hΦ (le_trans (genBound_6 4) hPowEqBy_755)) F z hDepIdentity_19
      (fun _ => none) logMax_2
  let c' : γ → K := fun j => algebraMap k K (c j)
  have hcs : ∀ j, AlgOfSize g (depInProof_14 c U ξ T) (c' j) := fun j => AlgebraMapCondition_3.algOfSizeDep hΦ j
  have hden : ∀ q : MvPolynomial γ ℤ, Bounded (G (G^[6] g)) q → aeval c' q ≠ 0 → z.val (aeval c' q) ≠ 0 := by
    intro q hq hq0Impl
    have hQ : QuotOfSize (G (G^[6] g)) c' (aeval c' q) :=
      ⟨q, 1, hq, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    have hqs : AlgOfSize (G (G (G^[6] g))) (depInProof_14 c U ξ T) (aeval c' q) :=
      (toSInProof E _ γ).1 c' (aeval c' q) (fun j => algOfSize_4 ((genBound_6 7).trans (it 6).ge) (hcs j)) hQ
    rw [it 6, it 7] at hqs
    exact (hz _ (algOfSize_4 (hPowEqPowBound_49 (by omega)) hqs)).2 hq0Impl
  obtain ⟨ν, onePoint_30, hMulEqBy_33, hCand_3⟩ := ProdLeProdOfSubsetOfOneLePosLogOneTheory.finitePlaceBound_2 hG diteEqLeftOfEqTrue (G (G^[6] g)) c' z
    (fun j => hmem (i := 0) (by omega) (hcs j)) hden
  have hOverBound : ∀ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) := by
    intro w hw
    have hR : 0 ≤ Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) :=
      add_nonneg (Real.log_nonneg (onePoint_30 _)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hμ1 w)))
    rcases isEmpty_or_nonempty ι' with hι | hι
    · rw [Real.iSup_of_isEmpty, Real.log_zero, neg_zero]; exact hR
    obtain ⟨i0, hi0Impl⟩ := Finite.exists_max fun i => w (z.val (t i))
    have hsup : (⨆ i, w (z.val (t i))) = w (z.val (t i0)) :=
      le_antisymm (ciSup_le hi0Impl) (le_ciSup (f := fun i => w (z.val (t i))) (Finite.bddAbove_range _) i0)
    rw [hsup]
    by_cases h0 : z.val (t i0) = 0
    · rw [h0, map_zero, Real.log_zero, neg_zero]; exact hR
    let expSymPowerSeries : Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n)) → K :=
      Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => t i / t i0) fun p => Φ.D p.2 (gConditionCondition_2 z w p.1.1))
    have hCardEqBy_185 : Fintype.card (Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n))) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have lamInProof_94 : G^[4] g + G^[4] g ≤ G^[5] g := (addLeMax_3 hG le_rfl le_rfl).1
      have lamInProof_96 : G^[4] g * G^[4] g ≤ G^[5] g := (addLeMax_3 hG le_rfl le_rfl).2
      have h6Impl : G^[4] g + G^[4] g + G^[4] g * G^[4] g ≤ G^[6] g := (addLeMax_3 hG lamInProof_94 lamInProof_96).1
      have hp : S'.card * Φ.n ≤ G^[4] g * G^[4] g := Nat.mul_le_mul hFilterEqBy_5 (hn.trans (genBound_6 4))
      have := genBound_6 4
      generalize S'.card * Φ.n = P at *
      generalize G^[4] g * G^[4] g = Q at *
      omega
    have hFamEqBy_3 : E.FamImpl (G^[6] g) expSymPowerSeries := by
      refine ⟨hCardLeG.trans (genBound_6 6), hCardEqBy_185, ?_⟩
      rintro (l | i | p)
      · exact algOfSize_4 (mono (by omega)) (hxs l)
      · exact algOfSize_4 (mono (by omega)) (hqs i i0)
      · exact algOfSize_4 (mono (by omega)) (hds w p.1 p.2)
    have hFamEqHcard : E.FamImpl (G^[6] g) c' :=
      ⟨hCardLeG.trans (genBound_6 6), hγ.trans (genBound_6 6), fun j => algOfSize_4 (genBound_6 6) (hcs j)⟩
    have hring : ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) → (∀ i, expSymPowerSeries i ∈ O) → (t i0)⁻¹ ∈ O := by
      intro O hOneBound_27 hyO
      by_contra hf
      have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => hOneBound_27 _ (algebraMapMemGen_3 hΦ.1 a)
      have hx : ∀ l, ξ l / ξ b ∈ O := fun l => hyO (Sum.inl l)
      have ht0Impl : t i0 ≠ 0 := by
        rintro h; apply hf; rw [h, inv_zero]; exact O.zero_mem
      have hv0Impl : O.valuation (t i0) < 1 := by
        have h1 : 1 < O.valuation (t i0)⁻¹ := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hf
        rwa [Valuation.one_lt_val_iff _ (inv_ne_zero ht0Impl), inv_inv] at h1
      have hnposInProof : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1 := by
        intro i
        have hq : O.valuation (t i / t i0) ≤ 1 := (O.valuation_le_one_iff _).2 (hyO (Sum.inr (Sum.inl i)))
        have he : t i = t i / t i0 * t i0 := by field_simp
        show O.valuation (t i) < 1
        rw [he, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hv0Impl
      obtain ⟨u, i, hu, hUMemO, hHgIdentity_3, hD⟩ :=
        hUBound_4 g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ b hΛ hb ι' τ hcard tendstoAtTop_25 hcodim O hk hx hnposInProof
      have hPMemS : u ∈ S' := Finset.mem_filter.2 ⟨hS0 u hu, hu⟩
      have hyDImpl : Φ.D i (gConditionCondition_2 z w u) ∈ O := hyO (Sum.inr (Sum.inr (⟨u, hPMemS⟩, i)))
      apply hD
      rcases unfoldEqInProof_69 z w u with h | h <;> rw [h] at hyDImpl
      · exact hyDImpl
      · have hu0 : u ≠ 0 := by rintro rfl; exact hD (by simp)
        have h2 : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have he : Φ.D i u = -(u ^ 2) * Φ.D i u⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(Φ.D i u)) * h2
        rw [he]
        exact O.mul_mem _ _ (O.neg_mem _ (O.pow_mem hUMemO 2)) hyDImpl
    have hNormEqLeMaxRight : ∀ j, w (z.val (expSymPowerSeries j)) ≤ μ w := by
      rintro (l | i | p)
      · exact (hV w hw l).trans (hμ1 w)
      · show w (z.val (t i / t i0)) ≤ μ w
        refine le_trans ?_ (hμ1 w)
        rw [div_eq_mul_inv, algebraMapInProof_2 z (ht i) (hti i0), eqOrNeInvZeroEq z (ht i0) (hti i0), map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (hi0Impl i) (apply_nonneg w _)
      · exact hMulEqLeMulOfPosLeft w p
    have hPowIdentity_667 : TendstoHeightPushCondition (G (G^[6] g)) E.y z := fun a ha =>
      hz a (algOfSize_4 ((it 6).le.trans (hPowEqPowBound_49 (by omega))) ha)
    have hfin := (hP E (G^[6] g) γ _ c' expSymPowerSeries (t i0)⁻¹ hFamEqHcard hFamEqBy_3
      (algOfSize_4 (mono (by omega : 1 ≤ 6)) (hAlgOfSizeIdentity_25 i0)) hring F z hPowIdentity_667 w.1 (μ w) (ν w.1)
      (hμ1 w) (onePoint_30 _) hNormEqLeMaxRight (fun a ha hA => hMulEqBy_33 w.1 a ha hA)).2 (fun x y => w.add_le x y)
    have hfin' : w (z.val (t i0))⁻¹ ≤ ν w.1 * μ w ^ G (G^[6] g) := by
      rw [← eqOrNeInvZeroEq z (ht i0) (hti i0)]; exact hfin
    have hpos : 0 < w (z.val (t i0)) := w.pos_iff.2 h0
    rw [← Real.log_inv, ← map_inv₀]
    calc Real.log (w (z.val (t i0))⁻¹) ≤ Real.log (ν w.1 * μ w ^ G (G^[6] g)) :=
          Real.log_le_log (by rw [map_inv₀]; positivity) hfin'
      _ = _ := by
          rw [Real.log_mul (by linarith [onePoint_30 w.1]) (by have := hμ1 w; positivity), Real.log_pow]
  have hsum : ∑ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      ∑ w ∈ V, Real.log (ν w.1) + (G (G^[6] g) : ℝ) * ∑ w ∈ V, Real.log (μ w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hOverBound
  have hLogLeCard : ∑ w ∈ V, Real.log (ν w.1) ≤ (G^[3] (G (G^[6] g) + Fintype.card γ) : ℝ) *
      (finrank ℚ F + ∑ j, logHeight₁ (z.val (c' j))) := by
    have h := hCand_3 V
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (onePoint_30 _))
    linarith
  have extInProof_21 : G (G^[6] g) = G^[7] g := it 6
  have hC : G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G^[11] g := by
    have h : G (G^[6] g) + Fintype.card γ ≤ G^[8] g :=
      (addLeMax_3 hG extInProof_21.le (hγ.trans (genBound_6 7))).1
    exact (monotoneGtPow hG 3 h).trans_eq (Function.iterate_add_apply G 3 8 g).symm
  have hLogBound_92 : G (G^[6] g) * G g2 + G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G' g := by
    have hPowEqLeTrans_52 : G g2 ≤ G^[9] g := (hG.1 hPowEqBy_524).trans (it 8).le
    have hPowEqLeTrans_38 : G (G^[6] g) ≤ G^[9] g := extInProof_21.le.trans (mono (by omega))
    have hprodImpl := (addLeMax_3 hG hPowEqLeTrans_38 hPowEqLeTrans_52).2
    exact (addLeMax_3 hG (hprodImpl.trans (mono (by omega))) hC).1.trans (hPowEqPowBound_49 (by omega))
  have hCardBound_19 : G^[3] (G (G^[6] g) + Fintype.card γ) * finrank ℚ F + G (G^[6] g) * G (g2 + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    have hDiscrEqOne : g ≤ g + finrank ℚ F := by omega
    have hDBound : ∀ i, finrank ℚ F ≤ G^[i] (g + finrank ℚ F) := fun i =>
      (addLeMax hG (g + finrank ℚ F) i).trans' (by omega)
    have carrierInProof_16 := (addLeMax_3 hG (hC.trans (monotoneGtPow hG 11 hDiscrEqOne)) (hDBound 11)).2
    have hs := (addLeMax_3 hG (hPowEqBy_524.trans (monotoneGtPow hG 8 hDiscrEqOne)) (hDBound 8)).1
    have hMvPolynomialEqZero : G (g2 + finrank ℚ F) ≤ G^[10] (g + finrank ℚ F) :=
      (hG.1 hs).trans (Function.iterate_succ_apply' G 9 _).ge
    have hCardEqBy_26 : G (G^[6] g) ≤ G^[10] (g + finrank ℚ F) :=
      extInProof_21.le.trans (powBoundInProof_363 hG (by omega) hDiscrEqOne)
    have hMulIdentityEqSqrt := (addLeMax_3 hG hCardEqBy_26 hMvPolynomialEqZero).2
    exact (addLeMax_3 hG carrierInProof_16 (hMulIdentityEqSqrt.trans (powBoundInProof_6 hG _ (by omega)))).1.trans
      (powBoundInProof_38 hJImpl (by omega) _)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  unfold LogForms.logHeightFinrank_6 at hSubmoduleSpan ⊢
  have hmid := add_le_add hLogLeCard (mul_le_mul_of_nonneg_left hSubmoduleSpan (Nat.cast_nonneg (α := ℝ) (G (G^[6] g))))
  refine le_trans hsum (le_trans hmid (expBound_22 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdisc ?_ ?_ ?_ ?_ ?_ ?_))
  · positivity
  · positivity
  · positivity
  · positivity
  · exact logHeight_nonneg _
  · unfold LogForms.heightOneSpectrumValuation_2
    exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  · exact Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  · positivity
  · positivity
  · positivity
  · rw [hg2]; push_cast; nlinarith
  · exact_mod_cast hLogBound_92
  · exact_mod_cast hCardBound_19

end Corollaries.LogCotangent
