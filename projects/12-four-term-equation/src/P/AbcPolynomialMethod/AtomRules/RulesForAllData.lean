import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

namespace Arithmetic.E.AtomRulesTheory.filterInProof
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem sumBound_68 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_68 l x hx).trans (Nat.le_add_left _ _)

theorem sumBound_67 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBound_67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem flatMapLeSum {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMapLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem rulesForAllData : ArithmeticCondition_146 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have hMaxIdentityIdentity : ∀ r ∈ T.rules, (up T s true r.S).ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have hForAllDataIdentity_2 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAllDataIdentity_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallImpl : ∀ x ∈ uniformMordellCountSharpEqRoot T s, x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxIdentityIdentity r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxIdentityIdentity r hr, hForAllDataIdentity_2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxIdentityIdentity r hr, hForAllDataIdentity_3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxIdentityIdentity r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hupImpl : ∀ (b : Bool) x, subalgebraMvPolynomial_2 (up T s b x) ≤ c * subalgebraMvPolynomial_2 x := fun b x => hW T s m h b x
  have hrule : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          subalgebraMvPolynomial_2).sum ≤ c * (3 * subalgebraMvPolynomial_2 (r.K T.o)) := by
    intro r hr
    have hS1 : subalgebraMvPolynomial_2 (up T s true r.S) ≤ c := by simpa [SubmoduleAtomRulesData.S, subalgebraMvPolynomial_2] using hupImpl true r.S
    have hK := hupImpl false (r.K T.o)
    have hplImpl : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          subalgebraMvPolynomial_2).sum ≤ (r.pl.map fun f => c * (subalgebraMvPolynomial_2 f.P + 1 + 1 + 1)).sum := by
      refine flatMapLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupImpl false f.P
      have h2 : subalgebraMvPolynomial_2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [subalgebraMvPolynomial_2] using hupImpl true (.atom (.t r.z {f.ϖ} r.θ))
      show subalgebraMvPolynomial_2 (up T s true r.S) + subalgebraMvPolynomial_2 (up T s false f.P) +
        (subalgebraMvPolynomial_2 (up T s true r.S) + subalgebraMvPolynomial_2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have heightLeFinrank := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => subalgebraMvPolynomial_2 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (subalgebraMvPolynomial_2 f.P + 1)).sum :=
      sumBound_67 _ _ r.pl fun f _ => by
        have := ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.oneBound_17 f.P
        omega
    rw [List.sum_map_mul_left] at hplImpl htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * subalgebraMvPolynomial_2 (r.K T.o) = c + c * (r.pl.map fun f => subalgebraMvPolynomial_2 f.P + 1).sum := by rw [heightLeFinrank]; ring
    have e0 : subalgebraMvPolynomial_2 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        subalgebraMvPolynomial_2 (up T s true r.S) + subalgebraMvPolynomial_2 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeffInProof_52 : ((uniformMordellCountSharpEqRoot T s).map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMapLeSum _ subalgebraMvPolynomial_2 (fun r => c * (3 * subalgebraMvPolynomial_2 (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * subalgebraMvPolynomial_2 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((uniformMordellCountSharpEqRoot T s).map subalgebraMvPolynomial_2).sum ≤ c * 3 * (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallImpl x hx, (sumBound_68 _ _ (List.mem_map_of_mem hx)).trans coeffInProof_52⟩, coeffInProof_52, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ uniformMordellCountSharpEqRoot T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end Arithmetic.E.AtomRulesTheory.filterInProof
