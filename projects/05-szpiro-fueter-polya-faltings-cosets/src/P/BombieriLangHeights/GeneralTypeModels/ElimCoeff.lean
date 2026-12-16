module

public import P.BombieriLangHeights.GeneralTypeModels.ArithmeticSchemeSettingCondition
public import P.BombieriLangHeights.GeneralTypeModels.Trans
public import P.BombieriLangHeights.GeneralTypeModels.OfFnSearchProcedure

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open ContainsIffMemToFinsuppSupportTheory

open MvPolynomial Encodable Arithmetic.V.EffectiveForm

def elimCoeff_3 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d : ℕ) : K :=
  if hj : d / (2 * G) < J then
    if hk : d % (2 * G) / 2 < f ⟨d / (2 * G), hj⟩ then
      if d % 2 = 0 then (v ⟨_, hj⟩ ⟨_, hk⟩).1 else (v ⟨_, hj⟩ ⟨_, hk⟩).2
    else 1
  else 1

lemma elimCoeffIdentity_3 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d j : ℕ) (hj : j < J) (k : ℕ) (hk : k < f ⟨j, hj⟩)
    (h1 : d / (2 * G) = j) (h2 : d % (2 * G) / 2 = k) :
    elimCoeff_3 G J f v d = if d % 2 = 0 then (v ⟨j, hj⟩ ⟨k, hk⟩).1 else (v ⟨j, hj⟩ ⟨k, hk⟩).2 := by
  subst h1 h2
  simp only [elimCoeff_3, hj, hk, dite_true]

lemma elimCoeffIdentity_4 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ) (hf : ∀ j, f j ≤ G)
    (v : (j : Fin J) → Fin (f j) → K × K) (j : Fin J) (k : Fin (f j)) :
    elimCoeff_3 G J f v (2 * G * j + 2 * k) = (v j k).1 ∧
      elimCoeff_3 G J f v (2 * G * j + 2 * k + 1) = (v j k).2 := by
  have hk : (k : ℕ) < G := lt_of_lt_of_le k.2 (hf j)
  have hG : 0 < 2 * G := by omega
  have hd : ∀ e < 2, (2 * G * j + (2 * k + e)) / (2 * G) = j ∧
      (2 * G * j + (2 * k + e)) % (2 * G) / 2 = k ∧ (2 * G * j + (2 * k + e)) % 2 = e := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.add_comm, mul_assoc, Nat.add_mul_mod_self_left]
      omega
  obtain ⟨h01Impl, hAddSubgroupBound, hAddNeZero_2⟩ := hd 0 (by norm_num)
  obtain ⟨h11Impl, h12, h13⟩ := hd 1 (by norm_num)
  rw [Nat.add_zero] at h01Impl hAddSubgroupBound hAddNeZero_2
  rw [← Nat.add_assoc] at h11Impl h12 h13
  constructor
  · rw [elimCoeffIdentity_3 G J f v _ j j.2 k k.2 h01Impl hAddSubgroupBound]
    simp [hAddNeZero_2]
  · rw [elimCoeffIdentity_3 G J f v _ j j.2 k k.2 h11Impl h12]
    simp [h13]

lemma mBound_6 {G J j m : ℕ} (hj : j < J) (hm : m ≤ G) : 2 * G * j + 2 * m ≤ 2 * G * J := by
  have h := Nat.mul_le_mul_left (2 * G) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

lemma spanUnivIdentity_12 {α β : Type} (p : β → α → Bool) (Q : β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true ∧ Q y) :
    ∃ spanUniv_3 : List β, spanUniv_3.length = l.length ∧ (spanUniv_3.zip l).all (fun q => p q.1 q.2) = true ∧
      ∀ y ∈ spanUniv_3, Q y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self
    obtain ⟨spanUniv_3, hlen, hallImpl, hQs⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    refine ⟨y :: spanUniv_3, by simp [hlen], by simp [hy, hallImpl], ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hQs z hz

lemma searchProcedureEqMvPolynomial (hL : SearchProcedureMvPolynomialCondition) {K : Type} [Field K] [CharZero K] (a B : ℕ)
    (ζ : ℕ → K) (submoduleInProof_33 : List (List ℕ)) (hALeB : a ≤ B)
    (hpos : ∀ (i : ℕ) (hi : i < submoduleInProof_33.length), ∀ m ∈ submoduleInProof_33[i], a ≤ m ∧ m < B ∧ ζ m ≠ 0)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < submoduleInProof_33.length), ∀ m ∈ submoduleInProof_33[i], (ζ m)⁻¹ ∈ O) :
    ∀ ch ∈ submoduleInProof_33.sections, ∃ c : SearchProcedure × SearchProcedure,
      (c.1.allContainsSearchProcedure a && c.2.allContains a ch && c.2.all fun m => m.2.any (a ≤ ·)) = true ∧
        mvPolynomialInProof_243 (c.1.intermediateFieldGt c.2) ∈ supported ℤ (Set.Iio B) ∧
          aeval ζ (mvPolynomialInProof_243 (c.1.intermediateFieldGt c.2)) = 0 := by
  intro ch hch
  have hF := List.mem_sections.1 hch
  have hlen : ch.length = submoduleInProof_33.length := hF.length_eq
  have hmem : ∀ (i : ℕ) (hi : i < ch.length), ch[i] ∈ submoduleInProof_33[i] := fun i hi => by
    simpa using hF.get hi (by omega)
  have hbdImpl : ∀ i ∈ ch, a ≤ i ∧ i < B := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hi
    obtain ⟨h1, h2, -⟩ := hpos i' (by omega) _ (hmem i' hi')
    exact ⟨h1, h2⟩
  have hcov' : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ j : Fin ch.length, (ζ ch[j])⁻¹ ∈ O := by
    intro O hO
    obtain ⟨i, hi, h⟩ := hcov O hO
    exact ⟨⟨i, by omega⟩, h _ (hmem i (by omega))⟩
  have hxz : ∀ j : Fin ch.length, (ζ ch[j])⁻¹ * ζ ch[j] = 1 := fun j =>
    inv_mul_cancel₀ (hpos j (by omega) _ (hmem j j.2)).2.2
  obtain ⟨e, P, he, hAsIdealIff, hSubringGtMvPolynomial, hsupp, hvalImpl⟩ :=
    allContainsIdentity hL a B ζ ch hbdImpl hALeB (fun j => (ζ ch[j])⁻¹) hxz hcov'
  exact ⟨(e, P), by simp [he, hAsIdealIff, hSubringGtMvPolynomial], hsupp, hvalImpl⟩

theorem fIdentityEtaleChart : ArithmeticSchemeSettingCondition_27 := by
  intro hL K _ _ a n ξ W hWs hPolynomialGtAlgebraMap hkerImpl hValuationIdentity J A hA
  classical
  have fIdentity : ∀ j, ∃ C' : EtaleChart (fun i : Fin a => ξ i) n, ValuationSubringGenCondition_2 (A j) C' ∧
      ∀ t : Fin (a + n + 1), ∃ i j k, C'.x j * ξ t = C'.x i - C'.x k :=
    fun j => mulEqSub_5 (A j) (fun t : Fin (a + n + 1) => ξ t)
  choose C fIdentity_68 fIdentity_69 using fIdentity
  set G := Finset.univ.sup fun j => n + (C j).s with hGdef
  have hG : ∀ j, n + (C j).s ≤ G := fun j =>
    Finset.le_sup (f := fun j => n + (C j).s) (Finset.mem_univ j)
  set L := 2 * G * J with hLdef
  set v : (j : Fin J) → Fin (n + (C j).s) → K × K := fun j k =>
    ((C j).x (finSumFinEquiv.symm k), ((C j).x (finSumFinEquiv.symm k))⁻¹) with hvImpl
  set κ : ℕ → K := elimCoeff_3 G J (fun j => n + (C j).s) v with hκ
  set ζ : ℕ → K := fun t => if t ≤ a + n then ξ t else κ (t - (a + n + 1)) with hζ
  have hCert : ∀ t ≤ a + n, ζ t = ξ t := fun t ht => by simp [hζ, ht]
  have hAddIdentity_351 : ∀ d, ζ (a + n + 1 + d) = κ d := fun d => by
    have h : ¬ a + n + 1 + d ≤ a + n := by omega
    simp only [hζ, h, ite_false]
    congr 1
    omega
  have hagreeImpl : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = aeval ξ f := fun f hf =>
    aevalIdentity_251 ζ ξ (fun t ht => hCert t (by simp only [Set.mem_Iio] at ht; omega))
      f hf
  have hagree' : ∀ f ∈ supported ℤ (Set.Iio (a + n)), aeval ζ f = aeval ξ f := fun f hf =>
    hagreeImpl f (supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hf)
  have infInProof_4 : ∀ (j : Fin J) (k : Fin (n + (C j).s)),
      ζ (a + n + 1 + 2 * G * j + 2 * k) = (C j).x (finSumFinEquiv.symm k) ∧
        ζ (a + n + 1 + 2 * G * j + 2 * k + 1) = ((C j).x (finSumFinEquiv.symm k))⁻¹ := by
    intro j k
    obtain ⟨h1, h2⟩ := elimCoeffIdentity_4 G J (fun j => n + (C j).s) hG v j k
    have e1 : a + n + 1 + 2 * G * j + 2 * k = a + n + 1 + (2 * G * j + 2 * k) := by ring
    have e2 : a + n + 1 + 2 * G * j + 2 * k + 1 = a + n + 1 + (2 * G * j + 2 * k + 1) := by ring
    rw [e2, e1, hAddIdentity_351, hAddIdentity_351]
    exact ⟨h1, h2⟩
  obtain ⟨cW, hcWImpl, hCert_6⟩ := mvPolynomialEqAllContains hL W (a + n + 1) [] fun i hi =>
    Or.inl (by simpa using mem_supported.1 hWs hi)
  choose D p hD hp aevalInProof_89 hAdjoinMembership using hValuationIdentity
  set fr : List (SearchProcedure × SearchProcedure) :=
    List.ofFn fun d : Fin L => (searchProcedure_6 hL (D (κ d)), searchProcedure_6 hL (p (κ d))) with hfr
  have hLengthOfFnIdentity : fr.length = L := List.length_ofFn
  have hSearchProcedureIdentity_2 : ∀ d : Fin fr.length, fr[d] = (searchProcedure_6 hL (D (κ d)), searchProcedure_6 hL (p (κ d))) :=
    fun d => by simp [hfr]
  have hMvPolynomialIdentity_149 : ∀ d : Fin fr.length, mvPolynomialInProof_243 fr[d].1 = D (κ d) := fun d => by
    rw [hSearchProcedureIdentity_2, searchProcedureEqF]
  have hMvPolynomialIdentity_103 : ∀ d : Fin fr.length, mvPolynomialInProof_243 fr[d].2 = p (κ d) := fun d => by
    rw [hSearchProcedureIdentity_2, searchProcedureEqF]
  have hD' : ∀ d : Fin fr.length, mvPolynomialInProof_243 fr[d].1 ∈ supported ℤ (Set.Iio (a + n)) := fun d => by
    rw [hMvPolynomialIdentity_149]; exact hD _
  have hp' : ∀ d : Fin fr.length, mvPolynomialInProof_243 fr[d].2 ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    fun d => by rw [hMvPolynomialIdentity_103]; exact hp _
  have aevalMvPolynomial_21 : ∀ d : Fin fr.length, aeval ζ (mvPolynomialInProof_243 fr[d].1) ≠ 0 := fun d => by
    rw [hMvPolynomialIdentity_149, hagree' _ (hD _)]; exact aevalInProof_89 _
  have hCert_2 : ∀ d : Fin fr.length,
      aeval ζ (mvPolynomialInProof_243 fr[d].1) * ζ (a + n + 1 + d) = aeval ζ (mvPolynomialInProof_243 fr[d].2) := fun d => by
    rw [hMvPolynomialIdentity_149, hMvPolynomialIdentity_103, hagree' _ (hD _), hagreeImpl _ (hp _), hAddIdentity_351]
    exact hAdjoinMembership _
  have hAlgebraMapIdentity_40 : aeval ζ (mvPolynomialInProof_243 cW) = 0 := by rw [hcWImpl, hagreeImpl _ hWs]; exact hPolynomialGtAlgebraMap
  have hkerImpl_2 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = 0 → mvPolynomialInProof_243 cW ∣ f :=
    fun f hf h0 => by rw [hcWImpl]; exact hkerImpl f hf (by rw [← hagreeImpl f hf]; exact h0)
  have hy : ∀ i : Fin a, ζ i = (fun i : Fin a => ξ i) i := fun i => hCert i (by omega)
  have hchart : ∀ j : Fin J, ∃ CC : SearchProcedureCarrier_3, CC.rangeEqTop = (List.finRange (n + (C j).s)).map
        (fun k : Fin (n + (C j).s) => a + n + 1 + 2 * G * j + 2 * (k : ℕ)) ∧
      CC.cNePolynomial a (a + n) = true ∧ ∀ q ∈ CC.searchProcedure_2,
        mvPolynomialInProof_243 q ∈ supported ℤ (Set.Iio (a + n + 1 + 2 * G * j + 2 * (n + (C j).s))) ∧
          aeval ζ (mvPolynomialInProof_243 q) = 0 := by
    intro j
    refine finRangeIdentity hL a n (a + n + 1 + 2 * G * j) ζ _ hy (C j) (by omega) ?_ ?_ ?_
    · intro i
      rw [elimEqFinSumFinEquiv]
      have := (infInProof_4 j (finSumFinEquiv i)).1
      rwa [Equiv.symm_apply_apply] at this
    · intro i
      rw [elimEqFinSumFinEquiv]
      have := (infInProof_4 j (finSumFinEquiv i)).2
      rwa [Equiv.symm_apply_apply] at this
    · intro t
      rw [hCert t (by omega)]
      exact fIdentity_69 j t
  choose CC hchart_6 hchart_4 hchart_3 using hchart
  set submoduleInProof_33 : List (List ℕ) := (List.ofFn CC).map fun C => C.rangeEqTop.map (· + 1) with locInProof_62
  have hSubmoduleIdentity_126 : submoduleInProof_33.length = J := by simp [locInProof_62]
  have hSubmoduleMembership_6 : ∀ (i : ℕ) (hi : i < submoduleInProof_33.length), ∀ m ∈ submoduleInProof_33[i],
      ∃ k : Fin (n + (C ⟨i, hSubmoduleIdentity_126 ▸ hi⟩).s), m = a + n + 1 + 2 * G * i + 2 * k + 1 := by
    intro i hi m hm
    simp only [locInProof_62, List.getElem_map, List.getElem_ofFn, hchart_6, List.map_map, List.mem_map,
      List.mem_finRange, true_and, Function.comp_apply] at hm
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, rfl⟩
  have hSubmoduleMembership_8 : ∀ (i : ℕ) (hi : i < submoduleInProof_33.length), ∀ m ∈ submoduleInProof_33[i],
      a ≤ m ∧ m < a + n + 1 + fr.length ∧ ζ m ≠ 0 := by
    intro i hi m hm
    obtain ⟨k, rfl⟩ := hSubmoduleMembership_6 i hi m hm
    have h1 := mBound_6 (G := G) (hSubmoduleIdentity_126 ▸ hi) (hG ⟨i, hSubmoduleIdentity_126 ▸ hi⟩)
    have h2 := k.2
    have h3 := (infInProof_4 ⟨i, hSubmoduleIdentity_126 ▸ hi⟩ k).2
    refine ⟨by omega, by rw [hLengthOfFnIdentity]; omega, ?_⟩
    rw [h3]
    exact inv_ne_zero ((C _).ne _)
  have hGenGt : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < submoduleInProof_33.length), ∀ m ∈ submoduleInProof_33[i], (ζ m)⁻¹ ∈ O := by
    intro O hO
    have hO' : ∀ c ∈ gen (fun i : Fin a => ξ i), c ∈ O := by
      have : (fun i : Fin a => ζ i) = fun i : Fin a => ξ i := funext hy
      rwa [this] at hO
    obtain ⟨j0Impl, hj0⟩ := hA O hO'
    have hC := (fIdentity_68 j0Impl).2 O hO' hj0
    refine ⟨j0Impl, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := hSubmoduleMembership_6 j0Impl (by omega) m hm
    rw [(infInProof_4 ⟨j0Impl, by omega⟩ k).2, inv_inv]
    exact hC _
  have hchoice := searchProcedureEqMvPolynomial hL a (a + n + 1 + fr.length) ζ submoduleInProof_33 (by omega) hSubmoduleMembership_8 hGenGt
  obtain ⟨canonicalHeights_14, hCanonicalHeights, hCanonicalHeights_3, hCanonicalHeights_2⟩ := spanUnivIdentity_12
    (fun (c : SearchProcedure × SearchProcedure) (ch : List ℕ) =>
      c.1.allContainsSearchProcedure a && c.2.allContains a ch && c.2.all fun m => m.2.any (a ≤ ·))
    (fun c => mvPolynomialInProof_243 (c.1.intermediateFieldGt c.2) ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧
      aeval ζ (mvPolynomialInProof_243 (c.1.intermediateFieldGt c.2)) = 0) submoduleInProof_33.sections hchoice
  have hSearchProcedureOfFn : ∀ q ∈ SearchProcedureCarrier_2.searchProcedure_2 (cW, fr, List.ofFn CC, canonicalHeights_14, []),
      mvPolynomialInProof_243 q ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧ aeval ζ (mvPolynomialInProof_243 q) = 0 := by
    intro q hq
    simp only [SearchProcedureCarrier_2.searchProcedure_2, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_map] at hq
    rcases hq with ⟨hCert_3, ⟨j, rfl⟩, hqjImpl⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨h1, h2⟩ := hchart_3 j q hqjImpl
      refine ⟨supported_mono (Set.Iio_subset_Iio ?_) h1, h2⟩
      have := mBound_6 (G := G) j.2 (hG j)
      rw [hLengthOfFnIdentity]
      omega
    · exact hCanonicalHeights_2 c hc
  obtain ⟨hCert_4, hCert_5, hCert_7⟩ := spanUnivIdentity_7
    (fun (cert : SearchProcedure × List SearchProcedure) q => cert.1.allContainsSearchProcedure (a + n) &&
      ((cert.1.mul q).intermediateFieldGt
        (SearchProcedure.inlIdentity_2 cert.2 (SearchProcedureCarrier_2.equations (cW, fr, [], [], []) (a + n)))).allCountP)
    (SearchProcedureCarrier_2.searchProcedure_2 (cW, fr, List.ofFn CC, canonicalHeights_14, [])) fun q hq => by
      obtain ⟨h1, h2⟩ := hSearchProcedureOfFn q hq
      obtain ⟨cert, hc1, hc2Impl⟩ := certIdentity hL (a + n) ζ cW fr hD' hp' aevalMvPolynomial_21 hAlgebraMapIdentity_40 hCert_2 hkerImpl_2
        q h1 h2
      exact ⟨cert, by simp [hc1, hc2Impl]⟩
  refine ⟨(cW, fr, List.ofFn CC, canonicalHeights_14, hCert_4), hcWImpl, ?_⟩
  simp only [SearchProcedureCarrier_2.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨hCert_6, ?_⟩, ?_⟩, hCanonicalHeights⟩, hCanonicalHeights_3⟩, hCert_5⟩, hCert_7⟩
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hd
    simp only [Bool.and_eq_true]
    refine ⟨?_, searchProcedureEqTrue hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hp _) hi)⟩
    simp only [SearchProcedure.allContainsSearchProcedure, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨searchProcedureEqTrue hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hD _) hi), ?_⟩
    have : ¬ (searchProcedure_6 hL (D (κ d))).allCountP = true := by
      rw [mvPolynomialEqZero_7 hL, searchProcedureEqF]
      intro h0
      exact aevalInProof_89 _ (by rw [h0, map_zero])
    simpa using this
  · rw [List.all_eq_true]
    intro C' hC'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC'
    exact hchart_4 j


end Arithmetic.V.SchemeSetting
