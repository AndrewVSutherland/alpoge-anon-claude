module
public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem spanUnivIdentity_7 {α β : Type} (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
      ∃ M : List β, M.length = l.length ∧ ∀ x ∈ l.zip M, P x.1 x.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM, hP⟩ := spanUnivIdentity_7 P l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: M, by simp [hM], ?_⟩
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact hP x hx

private theorem foldrIdentity_32 {n : ℕ}
    (haddImpl : ∀ p q : othersInProof_2, (othersInProof_2.add p q).aevalIdentity_20 n = p.aevalIdentity_20 n + q.aevalIdentity_20 n)
    (hspImpl : ∀ l : List (othersInProof_2 × othersInProof_2),
      (othersInProof_2.foldrInProof l).aevalIdentity_20 n = (l.map fun x => x.1.aevalIdentity_20 n * x.2.aevalIdentity_20 n).sum)
    (cs l₁ l₂ : List othersInProof_2) (h : cs.length = l₁.length + l₂.length) :
    (othersInProof_2.add (othersInProof_2.foldrInProof ((cs.take l₁.length).zip l₁))
        (othersInProof_2.foldrInProof ((cs.drop l₁.length).zip l₂))).aevalIdentity_20 n =
      (othersInProof_2.foldrInProof (cs.zip (l₁ ++ l₂))).aevalIdentity_20 n := by
  have hz :
      cs.zip (l₁ ++ l₂) = (cs.take l₁.length).zip l₁ ++ (cs.drop l₁.length).zip l₂ := by
    conv_lhs => rw [← List.take_append_drop l₁.length cs]
    exact List.zip_append (by simp [h])
  rw [haddImpl, hspImpl, hspImpl, hspImpl, hz, List.map_append, List.sum_append]

private theorem allRangeEqTrue {m : ℕ} {f : MvPolynomial (Fin m) ℤ} {c : othersInProof_2}
    (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin m, t.1.getD i 0 = e i) (ok : ℕ → Bool)
    (hok : ∀ v ∈ f.vars, ok v = true) : othersInProof_2.allRange m ok c = true := by
  simp only [othersInProof_2.allRange, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro t ht i hi
  obtain ⟨e, he, hte⟩ := hc t ht
  by_cases h0 : e ⟨i, hi⟩ = 0
  · exact Or.inr ((hte ⟨i, hi⟩).trans h0)
  · exact Or.inl (hok ⟨i, hi⟩
      ((mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h0⟩))

private theorem getDLtD {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    {c : othersInProof_2} (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin (n + 1), t.1.getD i 0 = e i)
    (hd : f.degreeOf (Fin.last n) < d) : ∀ t ∈ c, t.1.getD n 0 < d := by
  intro t ht
  obtain ⟨e, he, hte⟩ := hc t ht
  have h := hte (Fin.last n)
  rw [Fin.val_last] at h
  rw [h]
  exact lt_of_le_of_lt (monomial_le_degreeOf _ he) hd

private theorem logGtEqTrue_2 {n : ℕ} (s : MvPolynomialOthersDegreeOfListData n) (sc : OthersDegreeLeadingOthersData)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (hvImpl : s.LastOthersCondition v) :
    sc.logGt n v = true := by
  obtain ⟨hl, ho⟩ := hvImpl
  have submoduleZMod_125 : (v : ℕ) ≠ n := fun h => hl (Fin.ext (by simp [h]))
  have hvo : (v : ℕ) ∉ sc.others := by
    rw [hs]
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
    intro x hx hxv
    exact ho x hx (Fin.ext (by simp [hxv]))
  simp [OthersDegreeLeadingOthersData.logGt, submoduleZMod_125, hvo]

private theorem logGtEqTrue {n : ℕ} (s : MvPolynomialOthersDegreeOfListData n) (sc : OthersDegreeLeadingOthersData)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (hvImpl : s.OthersCastSuccCondition v) :
    (sc.logGt n v || v == n) = true := by
  by_cases hvl : v = Fin.last n
  · subst hvl
    simp
  · rw [Bool.or_eq_true]
    exact Or.inl (logGtEqTrue_2 s sc hs v ⟨hvl, hvImpl⟩)

theorem hcertCore : OfListCondition_4 := by
  intro hcompleteInProof hnfImpl hcert n ρ coreInProof_3 hI
  obtain ⟨hcode, hCombIdentity⟩ := hnfImpl hcompleteInProof
  obtain ⟨haddImpl, hsub, hmul, hpowImpl, -, hvar, hpd, hGt_18, htrunc, hspImpl, hHconst_3, -, -, -⟩ := hcompleteInProof
  rw [List.map_append] at hI
  obtain ⟨s, Δ, hF, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, hValueNonneg_42⟩, ⟨hEqInProof_50, hDvdPowSelfIdentity_2⟩, hmem, ⟨N, hcov⟩,
      hnot⟩ :=
    hcert n (ρ.map (othersInProof_2.aevalIdentity_20 n)) (coreInProof_3.map (othersInProof_2.aevalIdentity_20 n)) hI
  obtain ⟨hdegImpl, hlv, hrv, hrd, hRangeNotMem, hValuationLeOne, hDv, hrootsInProof_8⟩ := hF
  choose code codeHcode_2 codeHcode using hcode
  have hls : ∀ p : othersInProof_2, (othersInProof_2.flatMapTake n (List.ofFn s.mvPolynomialInProof_60) p).aevalIdentity_20 n =
      mvPolynomialInProof_262 s.mvPolynomialInProof_60 (p.aevalIdentity_20 (n + 1)) := by
    intro p
    rw [hGt_18 n _ p (List.length_ofFn ..)]
    simp [mvPolynomialInProof_262]
  have hG : (othersInProof_2.add (othersInProof_2.mul (code (n + 1) s.leading)
      (othersInProof_2.pow (othersInProof_2.existsArithmeticAbelianHeights n) s.degree)) (code (n + 1) s.remainder)).aevalIdentity_20 (n + 1) =
      s.mvPolynomialInProof_165 := by
    rw [haddImpl, hmul, hpowImpl, hvar (n + 1) n n.lt_succ_self, codeHcode_2, codeHcode_2]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : List othersInProof_2,
      E = othersInProof_2.add (othersInProof_2.mul (code (n + 1) s.leading)
        (othersInProof_2.pow (othersInProof_2.existsArithmeticAbelianHeights n) s.degree)) (code (n + 1) s.remainder) ::
        ((s.others.toList.map Fin.val).zip
          (s.others.toList.map fun x => code (n + 1) (s.aevalDistinct_3 x))).map
          fun x => othersInProof_2.intermediateFieldGt (othersInProof_2.mul (code (n + 1) s.denominator) (othersInProof_2.existsArithmeticAbelianHeights x.1))
            x.2 := ⟨_, rfl⟩
  have hEEqAlgebraMap : E.map (othersInProof_2.aevalIdentity_20 (n + 1)) =
      s.mvPolynomialInProof_165 :: s.others.toList.map s.mvPolynomialInProof_270 := by
    rw [hE, List.map_cons, hG, List.zip_map', List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hsub, hmul, hvar (n + 1) x (Nat.lt_succ_of_lt x.isLt), codeHcode_2,
      MvPolynomialOthersDegreeOfListData.mvPolynomialInProof_270]
    rfl
  have hspanImpl : Ideal.span s.equations = Ideal.ofList (E.map (othersInProof_2.aevalIdentity_20 (n + 1))) := by
    rw [hEEqAlgebraMap]
    congr 1
    ext p
    simp [MvPolynomialOthersDegreeOfListData.equations]
  have hEmem : ∀ e ∈ E, e.aevalIdentity_20 (n + 1) ∈ s.equations := by
    intro e he
    have h : e.aevalIdentity_20 (n + 1) ∈ E.map (othersInProof_2.aevalIdentity_20 (n + 1)) := List.mem_map_of_mem he
    rw [hEEqAlgebraMap] at h
    simpa [MvPolynomialOthersDegreeOfListData.equations] using h
  obtain ⟨M, lamInProof_80, hM⟩ := spanUnivIdentity_7 (fun (f : othersInProof_2) (cs : List othersInProof_2) =>
      cs.length = E.length ∧
        (othersInProof_2.foldrInProof (cs.zip E)).aevalIdentity_20 (n + 1) =
          (othersInProof_2.mul (code (n + 1) Δ) f).aevalIdentity_20 (n + 1))
      (ρ.map (othersInProof_2.trunc n)) (by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        refine hCombIdentity (n + 1) E _ ?_
        rw [← hspanImpl, hmul, codeHcode_2, htrunc]
        exact hmem _ (List.mem_map_of_mem hg))
  obtain ⟨submonoidEnd_2, hClosureMembership, hC⟩ := spanUnivIdentity_7
      (fun (e : othersInProof_2) (cf : List othersInProof_2 × List othersInProof_2) =>
        cf.1.length = ρ.length ∧ cf.2.length = coreInProof_3.length ∧
          (othersInProof_2.mul (othersInProof_2.pow (othersInProof_2.flatMapTake n (List.ofFn s.mvPolynomialInProof_60)
              (code (n + 1) Δ)) N)
            (othersInProof_2.pow (othersInProof_2.flatMapTake n (List.ofFn s.mvPolynomialInProof_60) e) N)).aevalIdentity_20 n =
          (othersInProof_2.add (othersInProof_2.foldrInProof (cf.1.zip ρ))
            (othersInProof_2.foldrInProof (cf.2.zip coreInProof_3))).aevalIdentity_20 n)
      E (by
        intro e he
        obtain ⟨cs, hcs, hCore_36⟩ := hCombIdentity n (ρ ++ coreInProof_3)
          ((othersInProof_2.mul (othersInProof_2.pow (othersInProof_2.flatMapTake n (List.ofFn s.mvPolynomialInProof_60)
              (code (n + 1) Δ)) N)
            (othersInProof_2.pow (othersInProof_2.flatMapTake n (List.ofFn s.mvPolynomialInProof_60) e) N)).aevalIdentity_20 n) (by
            rw [hmul, hpowImpl, hpowImpl, hls, hls, codeHcode_2, List.map_append]
            exact hcov _ (hEmem e he))
        rw [List.length_append] at hcs
        refine ⟨(cs.take ρ.length, cs.drop ρ.length), by simp [hcs], by simp [hcs], ?_⟩
        rw [foldrIdentity_32 (haddImpl n) (hspImpl n) cs ρ coreInProof_3 hcs, hCore_36])
  obtain ⟨sc, hscImpl⟩ : ∃ sc : OthersDegreeLeadingOthersData, sc = ⟨List.ofFn s.mvPolynomialInProof_60,
      s.others.toList.map Fin.val, s.degree, code (n + 1) s.leading, code (n + 1) s.remainder,
      code (n + 1) s.denominator, s.others.toList.map fun x => code (n + 1) (s.aevalDistinct_3 x),
      code (n + 1) Δ, code (n + 1) s.discriminant,
      (code (n + 1) s.gcdAInProof, code (n + 1) s.gcdBGcdA),
      (code (n + 1) q₁, code (n + 1) q₂, code (n + 1) q₃, code (n + 1) hEqInProof_50), M, N, submonoidEnd_2⟩ :=
    ⟨_, rfl⟩
  have hPowEqZeroLtIff_2 : sc.equations n = E := by
    rw [hscImpl, hE]
    rfl
  have hMvPolynomialIdentity_26 : (sc.mvPolynomialInProof_165 n).aevalIdentity_20 (n + 1) = s.mvPolynomialInProof_165 := by
    rw [hscImpl]
    exact hG
  refine ⟨sc, ?_, ?_⟩
  swap
  · rw [hscImpl]
    change (othersInProof_2.flatMapTake n (List.ofFn s.mvPolynomialInProof_60) (code (n + 1) Δ)).aevalIdentity_20 n ∉ _
    rw [hls, codeHcode_2, List.map_append]
    exact hnot
  rw [hscImpl] at hPowEqZeroLtIff_2 hMvPolynomialIdentity_26 ⊢
  simp only [OthersDegreeLeadingOthersData.check, hPowEqZeroLtIff_2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine ⟨List.length_ofFn .., List.Nodup.map Fin.val_injective (Finset.nodup_toList _), ?_,
    hdegImpl, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [lamInProof_80, List.length_map], ?_,
    hClosureMembership, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true y.isLt
  · exact allRangeEqTrue (codeHcode _ _) _ fun v hvImpl =>
      logGtEqTrue_2 s _ rfl v (hlv v hvImpl)
  · exact allRangeEqTrue (codeHcode _ _) _ fun v hvImpl =>
      logGtEqTrue s _ rfl v (hrv v hvImpl)
  · rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (getDLtD (codeHcode _ _) hrd t ht)
  · exact allRangeEqTrue (codeHcode _ _) _ fun v hvImpl =>
      logGtEqTrue_2 s _ rfl v (hRangeNotMem v hvImpl)
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact allRangeEqTrue (codeHcode _ _) _ fun v hvImpl =>
      logGtEqTrue s _ rfl v (hValuationLeOne x (Finset.mem_toList.1 hx) v hvImpl)
  · exact allRangeEqTrue (codeHcode _ _) _ fun v hvImpl =>
      logGtEqTrue_2 s _ rfl v (hDv v hvImpl)
  · rw [hHconst_3, haddImpl, hmul, hmul, hpd (n + 1) n n.lt_succ_self, hMvPolynomialIdentity_26, codeHcode_2, codeHcode_2, codeHcode_2]
    exact hrootsInProof_8
  · rw [hHconst_3, hmul, codeHcode_2, codeHcode_2, codeHcode_2]
    exact hq₁.symm
  · rw [hHconst_3, hmul, codeHcode_2, codeHcode_2, codeHcode_2]
    exact hq₂.symm
  · rw [hHconst_3, hmul, codeHcode_2, codeHcode_2, codeHcode_2]
    exact hValueNonneg_42.symm
  · rw [hHconst_3, hmul, hmul, hpowImpl, hpd (n + 1) n n.lt_succ_self, hMvPolynomialIdentity_26, codeHcode_2, codeHcode_2, codeHcode_2,
      List.length_map, Finset.length_toList]
    exact hDvdPowSelfIdentity_2.symm
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := hM x hx
    rw [Bool.and_eq_true, beq_iff_eq, hHconst_3]
    exact ⟨h1, h2.symm⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hC x hx
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, (hHconst_3 _ _ _).2 h3⟩

end Arithmetic.AbelianHeights
