import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open FunctionFieldCurves

namespace CardInsertOfNotMemValTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (y : PlaceImpl k K)

theorem cardMembership_11 (hM : PlaceValuationIdentityCondition_2) {ι : Type} (t : Finset ι) (n : ℤ) (f : ι → K)
    (h : ∀ j ∈ t, y.oneLeFinrank n (f j)) : y.oneLeFinrank (t.card * n) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr (by simp [y.valuationIdentityIffExp hM])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := y.algebraMapInProof_3 hM (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact y.leTransInProof (le_of_eq (by push_cast; ring)) this

theorem succPowSucc_2 (hM : PlaceValuationIdentityCondition_2) {n : ℤ} {a : K} (ha : y.oneLeFinrank n a) (m : ℕ) : y.oneLeFinrank (m * n) (a ^ m) := by
  have := cardMembership_11 y hM (Finset.range m) n (fun _ => a) (fun _ _ => ha)
  simpa using this

end CardInsertOfNotMemValTheory

open CardInsertOfNotMemValTheory in
theorem unfoldVAddPlace_2 : ArithmeticConditionCondition_32 := by
  intro hc hO hT k K _ _ _ _ X s b hb w φ hφ i
  have hM := hc.unfoldVAdd
  have hA := hc.addValuationWithTop
  have hC := hc.ratFunc
  obtain ⟨-, -, -, -, hy⟩ := hO k K X s b hb
  have hφ' : ∀ y : PlaceImpl k K, y.oneLeFinrank (-((w : ℤ) * X.K y)) φ := by
    intro y
    have := ((hc.placeCondition k K _ φ).1 hφ) y
    simpa using this
  have hfin : ∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → y.oneLeFinrank 0 (φ * endInProof_2 X b ^ w) := by
    intro y hx
    have h1 := hc.ratFunc_2 k K y X.x hx
    obtain ⟨-, -, hK, hnb, -⟩ := (hy y).2 (y.val X.x) h1
    have hz : ∀ j, y.oneLeFinrank 0 (X.x - algebraMap k K (b j)) := fun j => y.subEqAddNeg hM hA hx (y.algebraMapInProof_4 hC _)
    have hdel : y.oneLeFinrank (X.K y) (endInProof_2 X b) := by
      by_cases hr : y.val X.x ∈ Set.range b
      · obtain ⟨i₀, hi₀⟩ := hr
        unfold endInProof_2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := y.algebraMapInProof_3 hM (n := y.valuationIdentity (X.x - algebraMap k K (b i₀))) (Or.inr le_rfl)
          (cardMembership_11 y hM (Finset.univ.erase i₀) 0 _ fun j _ => hz j)
        refine y.leTransInProof ?_ h2
        rw [hK, hi₀]
        omega
      · rw [hnb hr]
        have := cardMembership_11 y hM Finset.univ 0 _ fun j _ => hz j
        simpa [endInProof_2] using this
    have := y.algebraMapInProof_3 hM (hφ' y) (succPowSucc_2 y hM hdel w)
    exact y.leTransInProof (le_of_eq (by ring)) this
  have hinf : ∀ y : PlaceImpl k K, ¬y.oneLeFinrank 0 X.x →
      y.oneLeFinrank (2 * w - w * s) (φ * endInProof_2 X b ^ w) ∧ y.valuationIdentity X.x = -1 := by
    intro y hx
    obtain ⟨hK, ho⟩ := (hy y).1 hx
    have hdel : y.oneLeFinrank (s * (-1)) (endInProof_2 X b) := by
      have := cardMembership_11 y hM Finset.univ (-1) (fun j => X.x - algebraMap k K (b j))
        fun j _ => Or.inr (le_of_eq (ho (b j)).symm)
      simpa [endInProof_2] using this
    have hGenIdentity := hφ' y
    rw [hK] at hGenIdentity
    refine ⟨y.leTransInProof (le_of_eq (by ring)) (y.algebraMapInProof_3 hM hGenIdentity (succPowSucc_2 y hM hdel w)), ?_⟩
    simpa using ho 0
  obtain ⟨hTr, hdegImpl⟩ := hT k K X ((φ * endInProof_2 X b ^ w) ^ i) fun y hx => by
    simpa using succPowSucc_2 y hM (hfin y hx) i
  refine ⟨hTr, hdegImpl _ fun y hx => ?_⟩
  obtain ⟨hgeImpl, hordImpl⟩ := hinf y hx
  refine y.leTransInProof (le_of_eq ?_) (succPowSucc_2 y hM hgeImpl i)
  rw [hordImpl]
  push_cast [Nat.cast_sub hb.two]
  ring

end Arithmetic.Parshin.Val
