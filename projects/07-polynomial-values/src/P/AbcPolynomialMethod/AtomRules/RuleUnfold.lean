import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem forAllDataIff_2 {α : Type} (q : α → Prop) (a b : submoduleInProof_6 α) : (a ⊓ b).ForAllDataInProof q ↔ a.ForAllDataInProof q ∧ b.ForAllDataInProof q := Iff.rfl

theorem accCardLeMul {α β : Type} (g : α → submoduleInProof_6 β) (c : ℕ) (hg : ∀ a, subalgebraMvPolynomial_2 (g a) ≤ c) (x : submoduleInProof_6 α) :
    subalgebraMvPolynomial_2 (x.accCard g) ≤ c * subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => simpa [submoduleInProof_6.accCard, subalgebraMvPolynomial_2] using hg a
  | sup x y ih ih' =>
    simp only [submoduleInProof_6.accCard, subalgebraMvPolynomial_2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [submoduleInProof_6.accCard, subalgebraMvPolynomial_2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem sumIdentity_49 {α : Type} (x₀ : submoduleInProof_6 α) : ∀ l : List (submoduleInProof_6 α), subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l) = subalgebraMvPolynomial_2 x₀ + (l.map subalgebraMvPolynomial_2).sum
  | [] => by simp [submoduleInProof_6.submoduleInProof_45]
  | a :: l => by
    have ih := sumIdentity_49 x₀ l
    simp only [submoduleInProof_6.submoduleInProof_45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, subalgebraMvPolynomial_2, ih]
    omega

theorem submoduleEqSum_5 {α : Type} (x₀ : submoduleInProof_6 α) : ∀ l : List (submoduleInProof_6 α), subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_118 x₀ l) = subalgebraMvPolynomial_2 x₀ + (l.map subalgebraMvPolynomial_2).sum
  | [] => by simp [submoduleInProof_6.submoduleInProof_118]
  | a :: l => by
    have ih := submoduleEqSum_5 x₀ l
    simp only [submoduleInProof_6.submoduleInProof_118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, subalgebraMvPolynomial_2, ih]
    omega

theorem submoduleIdentity_124 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => submoduleInProof_6.atom (f b)).map subalgebraMvPolynomial_2).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, submoduleIdentity_124 f l, subalgebraMvPolynomial_2]
    omega

section UltrafilterTendstoAtTopRepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : UltrafilterTendstoAtTopRepData) {V : Type} [Zero V]

theorem depLeMax : subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) ≤ 2 * max (Fintype.card (G.FamElimInrDepNilData dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.FamElimInrDepNilData dep))
  rw [Finset.card_univ] at hlen
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · simp only [subalgebraMvPolynomial_2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [submoduleEqSum_5, List.map_map]
    have hfunImpl : (subalgebraMvPolynomial_2 ∘ G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s (V := V) : G.FamElimInrDepNilData dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hfunImpl, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s β : submoduleInProof_6 (G.DepTightData dep V)) = 2 := rfl
    rw [h2]
    omega

theorem depIdentity_56 : subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s : submoduleInProof_6 (G.DepTightData dep V)) =
    subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) + 1 + Fintype.card (G.FamElimInrDepNilData dep) := by
  have h := sumIdentity_49 (submoduleInProof_6.atom (G.UltrafilterTendstoAtTopRepData.aevalEqRange dep s 1 1 : G.DepTightData dep V))
    ((Finset.univ : Finset (G.FamElimInrDepNilData dep)).toList.map fun β => submoduleInProof_6.atom (G.UltrafilterTendstoAtTopRepData.integralIdentity dep β (s.A + s.ε * s.N)))
  rw [submoduleIdentity_124, Finset.length_toList, Finset.card_univ] at h
  show subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) + subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 _ _) = _
  rw [h]
  simp only [subalgebraMvPolynomial_2]
  omega

theorem depIdentity_70 (a : Arithmetic.IhCases ι V) : subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.S dep s a) =
    subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.M dep s : submoduleInProof_6 (G.DepTightData dep V)) + 1 + subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s : submoduleInProof_6 (G.DepTightData dep V)) := by
  cases a <;> rfl

theorem depLeMax_2 (a : Arithmetic.IhCases ι V) :
    subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.S dep s a) ≤ 5 * max (Fintype.card (G.FamElimInrDepNilData dep)) 1 + 2 := by
  rw [depIdentity_70, depIdentity_56]
  have h1 := depLeMax dep s (V := V)
  have h2 : Fintype.card (G.FamElimInrDepNilData dep) ≤ max (Fintype.card (G.FamElimInrDepNilData dep)) 1 := le_max_left _ _
  omega

theorem cardBound_46 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.FamElimInrDepNilData dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.FamElimInrDepNilData dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.FamElimInrDepNilData dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end UltrafilterTendstoAtTopRepData

theorem cardDep : ArithmeticOrderReductionHypotheses_7 := by
  intro T s m h b x
  have hk := h.wf.card
  have hAddBound_18 : Fintype.card (G.FamElimInrDepNilData T.dep) ≤ m ^ 2 := by
    have h1 := cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hm2Impl : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : Arithmetic.IhCases T.ι T.V,
      subalgebraMvPolynomial_2 (G.UltrafilterTendstoAtTopRepData.S (V := Pt T) T.dep s (G.pointInProof (fun v => ((v, b) : Pt T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := depLeMax_2 (V := Pt T) T.dep s (G.pointInProof (fun v => ((v, b) : Pt T)) a)
    have h4 : max (Fintype.card (G.FamElimInrDepNilData T.dep)) 1 ≤ m ^ 2 := max_le hAddBound_18 hm2Impl
    generalize m ^ 2 = M at *
    omega
  exact accCardLeMul _ _ hS x

theorem ruleUnfold : ArithmeticRulesCondition_3 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SubmoduleAtomRulesData.K at hK
  rw [submoduleInProof_6.forAllData] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Arithmetic.SubmoduleAtomRulesData.K
    rw [sumIdentity_49, List.map_map]
    rfl
  · have hf' := (forAllDataIff_2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((submoduleInProof_6.atomIff _ _).1 hf'.2).1⟩

end Arithmetic.E.AtomRulesTheory
