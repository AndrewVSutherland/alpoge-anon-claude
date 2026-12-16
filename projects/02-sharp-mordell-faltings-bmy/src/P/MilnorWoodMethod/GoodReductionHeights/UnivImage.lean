import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (DominatesImpl)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def subalgebraInProof_128 (A : Subalgebra k K) (q : PrimeSpectrum A) : Subalgebra k K where
  carrier := asIdealInProof A q
  mul_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
    rw [e]
    exact A.mul_mem h h'
  add_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x + x') = (s' : K) * ((s : K) * x) + (s : K) * ((s' : K) * x') := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem s'.2 h) (A.mul_mem s.2 h')
  algebraMap_mem' r :=
    ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

private lemma xMemSubalgebra_3 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ subalgebraInProof_128 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma valuationEqOne_212 {A : Subalgebra k K} {q : PrimeSpectrum A}
    (hq : q.asIdeal.IsMaximal) :
    ∃ O : ValuationSubring K, (∀ x ∈ A, x ∈ O) ∧ (∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1) ∧
      ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1 := by
  obtain ⟨O, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (q.asIdeal : Ideal A) hq.ne_top
  have hA : ∀ x ∈ A, x ∈ O := fun x hx => hle hx
  have hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff (A := O)).mp (hI ⟨r, hr, rfl⟩)
  refine ⟨O, hA, hlt, fun s hs => ?_⟩
  by_contra hNeInProof
  have hlt1 : O.valuation (s : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hA _ s.2)) hNeInProof
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hs
  have h1 : O.valuation ((y * s : A) : K) < 1 := by
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (hA _ y.2))) hlt1
  have h2 := Valuation.map_add_lt _ h1 (hlt i hi)
  rw [← Subalgebra.coe_add, hyi] at h2
  simp at h2

private def cardInProof_122 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩))).trans (Fintype.equivFin ι).symm
  e.trans (Equiv.swap (e 0) i₀)

private lemma cardIdentity_193 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : cardInProof_122 i₀ 0 = i₀ := by
  simp [cardInProof_122]

private def modelInProof_38 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K) (i₀ : ι) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun i => f i / f i₀) = ⊤) : Model k K where
  M := Fintype.card ι - 1
  x j := f (cardInProof_122 i₀ j) / f i₀
  x_zero := by simp [cardIdentity_193, div_self (hf i₀)]
  x_ne j := div_ne_zero (hf _) (hf i₀)
  adjoin_x := by
    rw [← hgen]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(cardInProof_122 i₀).symm i, by simp⟩

private lemma updateIdentity_40 {m : ℕ} (α : Fin m → K) (hα : ∀ s, α s ≠ 0) (s : Fin m) (t : K) :
    (∏ s', Function.update α s t s') / ∏ s', α s' = t / α s := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp
  · intro s' _ hs'
    rw [Function.update_of_ne hs', div_self (hα s')]
  · simp

private lemma subalgebraMembership_27 {A : Subalgebra k K} {q : PrimeSpectrum A} {O : ValuationSubring K}
    (hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1)
    (hu : ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1) {t : K}
    (ht : t ∈ subalgebraInProof_128 A q) (ht' : t⁻¹ ∈ O) (h0 : t ≠ 0) : t⁻¹ ∈ subalgebraInProof_128 A q := by
  obtain ⟨s, hs, hst⟩ := ht
  have hvImpl : 1 ≤ O.valuation t := by
    have h1 : O.valuation t * O.valuation t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc (1 : _) = O.valuation t * O.valuation t⁻¹ := h1.symm
      _ ≤ O.valuation t := mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr ht')
  refine ⟨⟨(s : K) * t, hst⟩, fun hq => ?_, ?_⟩
  · have h := hlt _ hq
    simp only [map_mul, hu s hs, one_mul] at h
    exact absurd hvImpl (not_le.mpr h)
  · show (s : K) * t * t⁻¹ ∈ A
    rw [mul_inv_cancel_right₀ h0]
    exact s.2

theorem univImage_9 : ArithmeticConeCondition_3 := by
  intro hG k K _ _ _ _ n P ⟨W⟩ htrImpl hP hdom
  classical
  let V : Fin 7 → Finset K := ![Finset.univ.image W.x, (Finset.univ.image (P.w 0)).erase 0,
    (Finset.univ.image (P.w 1)).erase 0, (Finset.univ.image (P.w 2) ∪ Finset.univ.image (P.w 3)).erase 0,
    (Finset.univ.image (P.w 3)).erase 0, (Finset.univ.image (P.w 4)).erase 0,
    insert 1 ((Finset.univ.image (P.w 4)).erase 0)]
  have hV0 : ∀ s, ∀ t ∈ V s, t ≠ 0 := by
    intro s t ht
    fin_cases s <;> simp [V] at ht
    · obtain ⟨a, rfl⟩ := ht; exact W.x_ne a
    all_goals first | exact ht.1 | (rcases ht with rfl | ht; exacts [one_ne_zero, ht.1])
  have mem : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ j, P.w i j ≠ 0 → P.w i j ∈ V s := by
    intro i s h j hj
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [V, hj]
  have back : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (3, 4), (4, 5)] →
      ∀ t ∈ V s, ∃ j, P.w i j = t := by
    intro i s h t ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V] at ht <;> exact ht.2
  have hBack : ∀ t ∈ V 3, (∃ j, P.w 2 j = t) ∨ ∃ j, P.w 3 j = t := fun t ht => by
    simp [V] at ht
    exact ht.2
  have hTIdentity_4 : ∀ t ∈ V 6, t = 1 ∨ ∃ j, P.w 4 j = t := fun t ht => by
    simp [V] at ht
    rcases ht with h | h
    exacts [.inl h, .inr h.2]
  have coreInProof_40 : (1 : K) ∈ V 6 := by simp [V]
  have hNeInProof : ∀ s, (V s).Nonempty := by
    intro s
    fin_cases s
    · exact ⟨W.x 0, by simp [V]⟩
    · obtain ⟨j, hj⟩ := hP 0; exact ⟨_, mem 0 1 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 1; exact ⟨_, mem 1 2 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 2; exact ⟨_, mem 2 3 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 3; exact ⟨_, mem 3 4 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 4; exact ⟨_, mem 4 5 (by simp) j hj⟩
    · exact ⟨1, coreInProof_40⟩
  have hupd : ∀ α ∈ Fintype.piFinset V, ∀ s t, t ∈ V s → Function.update α s t ∈ Fintype.piFinset V := by
    intro α hα s t ht
    rw [Fintype.mem_piFinset] at hα ⊢
    intro s'
    rcases eq_or_ne s' s with rfl | h
    · simpa using ht
    · rw [Function.update_of_ne h]; exact hα s'
  have hmemV : ∀ α ∈ Fintype.piFinset V, ∀ s, α s ≠ 0 := fun α hα s =>
    hV0 s _ (Fintype.mem_piFinset.mp hα s)
  let α₀ : Fin 7 → K := Function.update (fun s => (hNeInProof s).choose) 0 1
  have hα₀ : α₀ ∈ Fintype.piFinset V :=
    hupd _ (Fintype.mem_piFinset.mpr fun s => (hNeInProof s).choose_spec) 0 1 (by simpa [V] using ⟨0, W.x_zero⟩)
  let F : Fintype.piFinset V → K := fun α => ∏ s, α.1 s
  have hF : ∀ α, F α ≠ 0 := fun α => Finset.prod_ne_zero_iff.mpr fun s _ => hmemV α.1 α.2 s
  have hgen : IntermediateField.adjoin k (Set.range fun α => F α / F ⟨α₀, hα₀⟩) = ⊤ := by
    rw [eq_top_iff, ← W.adjoin_x, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨⟨Function.update α₀ 0 (W.x a), hupd _ hα₀ 0 _ (by simp [V])⟩, ?_⟩
    simp only [F]
    rw [updateIdentity_40 α₀ (hmemV _ hα₀) 0 (W.x a)]
    simp [α₀]
  let Y₀ := modelInProof_38 (k := k) F ⟨α₀, hα₀⟩ hF hgen
  let e := cardInProof_122 (⟨α₀, hα₀⟩ : Fintype.piFinset V)
  have hx : ∀ j j', Y₀.x j / Y₀.x j' = F (e j) / F (e j') := fun j j' =>
    div_div_div_cancel_right₀ (hF _) _ _
  let valuationLePow : Fintype.piFinset V → Prop := fun α => α.1 3 ∈ Finset.univ.image (P.w 3)
  let g : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun j => if valuationLePow (e j) then X j else 0
  have hg : ∀ j, aeval Y₀.x (g j) = if valuationLePow (e j) then Y₀.x j else 0 := by
    intro j; simp only [g]; split_ifs <;> simp
  have hhom : ∀ j, (g j).IsHomogeneous 1 := by
    intro j; simp only [g]; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have hbdImpl : ∀ α (hα : α ∈ Fintype.piFinset V) j (hj : P.w 3 j ≠ 0),
      valuationLePow (e (e.symm ⟨Function.update α 3 (P.w 3 j), hupd α hα 3 _ (mem 3 3 (by simp) j hj)⟩)) := by
    intro α hα j hj
    simp [valuationLePow]
  obtain ⟨hAbsLeIdentity_2, hLamDistinct⟩ := hP 3
  obtain ⟨Y, hY⟩ := hG.logInProof_20 k K Y₀ n (Y₀.M + 1) 1 g htrImpl hhom
    ⟨e.symm ⟨_, hupd _ hα₀ 3 _ (mem 3 3 (by simp) hAbsLeIdentity_2 hLamDistinct)⟩, by
      convert Y₀.x_ne (e.symm ⟨_, hupd _ hα₀ 3 _ (mem 3 3 (by simp) hAbsLeIdentity_2 hLamDistinct)⟩) using 1
      exact (hg _).trans (ite_eq_left (hbdImpl _ hα₀ hAbsLeIdentity_2 hLamDistinct))⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, a, l, hz, hspanImpl, hgl, hupImpl, hdownImpl⟩ := hb q hq
  let S := subalgebraInProof_128 (Y.chartImpl b) q
  let β : Fin 7 → K := (e b₀).1
  have hβ : ∀ s, β s ∈ V s := Fintype.mem_piFinset.mp (e b₀).2
  have hNeDistinct : ∀ s, β s ≠ 0 := hmemV _ (e b₀).2
  have hsub : ∀ j, F (e j) / F (e b₀) ∈ S := fun j => by
    have h : Y₀.x j / Y₀.x b₀ ∈ S := xMemSubalgebra_3 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
    convert h using 1
    exact (hx j b₀).symm
  have infInProof_4 : ∀ s t, t ∈ V s → t / β s ∈ S := by
    intro s t ht
    have h := hsub (e.symm ⟨Function.update β s t, hupd β (e b₀).2 s t ht⟩)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β s t, _⟩ / F (e b₀) = t / β s from
      updateIdentity_40 β hNeDistinct s t] at h
  have hfam : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ c, c = β s → ∀ j, P.w i j / c ∈ S := by
    intro i s hi c hc j
    by_cases h : P.w i j = 0
    · rw [h, zero_div]; exact S.zero_mem
    · rw [hc]; exact infInProof_4 s _ (mem i s hi j h)
  obtain ⟨j1Impl, hj1⟩ := back 0 1 (by simp) _ (hβ 1)
  obtain ⟨j2Impl, hj2⟩ := back 1 2 (by simp) _ (hβ 2)
  obtain ⟨expLeNorm, realInProof_36⟩ := back 3 4 (by simp) _ (hβ 4)
  obtain ⟨logLeMul, hltInProof⟩ := back 4 5 (by simp) _ (hβ 5)
  have hPowIdentity_11 : P.w 3 expLeNorm ≠ 0 := realInProof_36 ▸ hNeDistinct 4
  have hOneBound_37 : P.w 4 (logLeMul) ≠ 0 := hltInProof ▸ hNeDistinct 5
  let m : K := ∏ i, z i ^ a i
  have hm : m ∈ S := Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i).1 _
  have hByIdentity_816 : ∀ j, valuationLePow (e j) → F (e j) / F (e b₀) / m ∈ S := by
    intro j hj
    have e1 : aeval Y₀.x (g j) / Y₀.x b₀ ^ 1 / m = F (e j) / F (e b₀) / m :=
      congrArg (· / m) ((congrArg₂ (· / ·) ((hg j).trans (ite_eq_left hj)) (pow_one _)).trans (hx j b₀))
    exact (congrArg (fun x => x ∈ S) e1).mp (hdownImpl j)
  have hD : P.w 3 expLeNorm / β 3 / m ∈ S := by
    have h := hByIdentity_816 _ (hbdImpl β (e b₀).2 expLeNorm hPowIdentity_11)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β 3 (P.w 3 expLeNorm), _⟩ / F (e b₀) = P.w 3 expLeNorm / β 3 from
      updateIdentity_40 β hNeDistinct 3 _] at h
  have hbl : valuationLePow (e l) := by
    by_contra hn
    exact hgl ((hg l).trans (ite_eq_right hn))
  have hU : m / (P.w 3 expLeNorm / β 3) ∈ S := by
    have hNormIdentity : m / (F (e l) / F (e b₀)) ∈ S := by
      have e1 : m / (aeval Y₀.x (g l) / Y₀.x b₀ ^ 1) = m / (F (e l) / F (e b₀)) :=
        congrArg (m / ·) ((congrArg₂ (· / ·) ((hg l).trans (ite_eq_left hbl)) (pow_one _)).trans (hx l b₀))
      exact (congrArg (fun x => x ∈ S) e1).mp hupImpl
    let γ : Fin 7 → K := (e l).1
    have hγ : ∀ s, γ s ∈ V s := Fintype.mem_piFinset.mp (e l).2
    obtain ⟨j, hj⟩ : ∃ j, P.w 3 j = γ 3 := by simpa [valuationLePow] using hbl
    have hsplit : F (e l) / F (e b₀) = γ 3 / β 3 * ∏ s ∈ Finset.univ.erase 3, γ s / β s := by
      simp only [F]
      rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 3)]
    have hr : ∏ s ∈ Finset.univ.erase 3, γ s / β s ∈ S := Subalgebra.prod_mem _ fun s _ => infInProof_4 s _ (hγ s)
    have hr0 : ∏ s ∈ Finset.univ.erase 3, γ s / β s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => div_ne_zero (hmemV _ (e l).2 s) (hNeDistinct s)
    have hj0 : P.w 3 j ≠ 0 := hj ▸ hmemV _ (e l).2 3
    have hu := S.mul_mem (hfam 3 4 (by simp) _ realInProof_36 j) hr
    have key : m / (P.w 3 expLeNorm / β 3) =
        m / (F (e l) / F (e b₀)) * (P.w 3 j / P.w 3 expLeNorm * ∏ s ∈ Finset.univ.erase 3, γ s / β s) := by
      rw [hsplit, ← hj]
      field_simp [hNeDistinct 3]
    rw [key]
    exact S.mul_mem hNormIdentity hu
  obtain ⟨l2Impl, hw2Impl, hBack_2, hD2Impl, hU2Impl⟩ : ∃ l2Impl, P.w 2 l2Impl ≠ 0 ∧ (∀ j, P.w 2 j / P.w 2 l2Impl ∈ S) ∧
      P.w 3 expLeNorm / P.w 2 l2Impl / m ∈ S ∧ m / (P.w 3 expLeNorm / P.w 2 l2Impl) ∈ S := by
    by_cases hB : ∃ j0Impl, P.w 3 j0Impl = β 3
    · obtain ⟨j0Impl, hj0⟩ := hB
      obtain ⟨O, placeCondition_9, hChart, hOu⟩ := valuationEqOne_212 (A := Y.chartImpl b) hq
      have hk : ∀ c : k, algebraMap k K c ∈ O := fun c => placeCondition_9 _ ((Y.chartImpl b).algebraMap_mem c)
      obtain ⟨l2Impl, hl2Impl⟩ := hdom expLeNorm O hk
      have hw2Impl : P.w 2 l2Impl ≠ 0 := by
        intro h
        rw [h, map_zero] at hl2Impl
        exact hPowIdentity_11 ((Valuation.zero_iff _).mp (le_antisymm hl2Impl zero_le))
      have hCBound_5 : β 3 / P.w 3 expLeNorm ∈ S := by
        rw [← hj0]; exact hfam 3 4 (by simp) _ realInProof_36 j0Impl
      have ht : P.w 2 l2Impl / P.w 3 expLeNorm ∈ S := by
        have h := S.mul_mem (infInProof_4 3 _ (mem 2 3 (by simp) l2Impl hw2Impl)) hCBound_5
        rwa [show P.w 2 l2Impl / β 3 * (β 3 / P.w 3 expLeNorm) = P.w 2 l2Impl / P.w 3 expLeNorm by field_simp [hNeDistinct 3]] at h
      have ht' : (P.w 2 l2Impl / P.w 3 expLeNorm)⁻¹ ∈ O := by
        rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ hl2Impl zero_le
      have hc : P.w 3 expLeNorm / P.w 2 l2Impl ∈ S := by
        have h := subalgebraMembership_27 hChart hOu ht ht' (div_ne_zero hw2Impl hPowIdentity_11)
        rwa [inv_div] at h
      have hMeasurableConstIdentity : 1 / m ∈ S := by
        have h := hByIdentity_816 b₀ (Finset.mem_image.mpr ⟨j0Impl, Finset.mem_univ _, hj0⟩)
        rwa [div_self (hF _)] at h
      refine ⟨l2Impl, hw2Impl, fun j => ?_, ?_, ?_⟩
      · by_cases h : P.w 2 j = 0
        · rw [h, zero_div]; exact S.zero_mem
        · have h' := S.mul_mem (S.mul_mem (infInProof_4 3 _ (mem 2 3 (by simp) j h)) hCBound_5) hc
          rwa [show P.w 2 j / β 3 * (β 3 / P.w 3 expLeNorm) * (P.w 3 expLeNorm / P.w 2 l2Impl) = P.w 2 j / P.w 2 l2Impl by
            field_simp [hNeDistinct 3]] at h'
      · rw [div_eq_mul_one_div (P.w 3 expLeNorm / P.w 2 l2Impl) m]
        exact S.mul_mem hc hMeasurableConstIdentity
      · rw [div_div_eq_mul_div, mul_div_assoc]
        exact S.mul_mem hm ht
    · obtain ⟨l2Impl, hl2Impl⟩ := (hBack _ (hβ 3)).resolve_right hB
      refine ⟨l2Impl, hl2Impl ▸ hNeDistinct 3, hfam 2 3 (by simp) _ hl2Impl, ?_, ?_⟩
      · rw [hl2Impl]; exact hD
      · rw [hl2Impl]; exact hU
  refine ⟨z, a, ![j1Impl, j2Impl, l2Impl, expLeNorm, logLeMul], ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, hspanImpl, fun i => (hz i).2.2, ?_⟩, ?_⟩
  · have hMatrixBound : completionIdentity (fun j : Fin (0 + 2) => (![0, 1] : Fin (0 + 2) → K) j / ![0, 1] 1) = -1 := by
      have h0 : (Finset.univ : Finset (Fin (0 + 2))).erase 0 = {1} := by ext j; fin_cases j <;> simp
      have h1 : (Finset.univ : Finset (Fin (0 + 2))).erase 1 = {0} := by ext j; fin_cases j <;> simp
      rw [completionIdentity, Fin.prod_univ_two, h0, h1]
      simp
    refine ⟨1, by simp, fun j => ?_, ?_, ?_⟩
    · show _ ∈ S
      fin_cases j
      · simp
      · simp
    · show _ ∈ S
      rw [hMatrixBound]
      simp
    · show _ ∈ S
      rw [hMatrixBound]
      simp
  · refine ⟨fun i => ?_, ?_, hD2Impl, hU2Impl⟩
    · fin_cases i
      · exact ⟨hj1 ▸ hNeDistinct 1, hfam 0 1 (by simp) _ hj1⟩
      · exact ⟨hj2 ▸ hNeDistinct 2, hfam 1 2 (by simp) _ hj2⟩
      · exact ⟨hw2Impl, hBack_2⟩
      · exact ⟨hPowIdentity_11, hfam 3 4 (by simp) _ realInProof_36⟩
      · exact ⟨hOneBound_37, hfam 4 5 (by simp) _ hltInProof⟩
    · show P.w 4 logLeMul ∈ S ∨ (P.w 4 logLeMul)⁻¹ ∈ S
      rcases hTIdentity_4 _ (hβ 6) with h6Impl | ⟨p, hp⟩
      · left
        have h := infInProof_4 6 _ (mem 4 6 (by simp) logLeMul hOneBound_37)
        rwa [h6Impl, div_one] at h
      · right
        have h := S.mul_mem (infInProof_4 6 1 coreInProof_40) (hfam 4 5 (by simp) _ hltInProof p)
        rwa [hp, show 1 / β 6 * (β 6 / P.w 4 logLeMul) = (P.w 4 logLeMul)⁻¹ by field_simp [hNeDistinct 6]] at h

end Arithmetic.MilnorWood.Cone
