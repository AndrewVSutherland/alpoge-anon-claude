import P.AbcPolynomialMethod.AtomRules.ComputableArithmeticCondition

namespace Arithmetic.E.AtomRulesTheory.filterInProof
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem arithmeticInProof_350 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : Arithmetic.IhCases ι V), a.SubringLamCondition k → a.SubringLamCondition k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem sumBound_158 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_158 l x hx).trans (Nat.le_add_left _ _)

theorem oneBound_440 {α : Type} : ∀ (x : submoduleInProof_6 α), 1 ≤ subalgebraMvPolynomial_2 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y
    have := oneBound_440 x
    omega
  | .inf x y => by
    show 1 ≤ subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y
    have := oneBound_440 x
    omega

theorem submoduleBound_117 {α : Type} (x₀ : submoduleInProof_6 α) : ∀ (l : List (submoduleInProof_6 α)), ∀ x ∈ l, subalgebraMvPolynomial_2 x ≤ subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show subalgebraMvPolynomial_2 x ≤ subalgebraMvPolynomial_2 y + subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (submoduleBound_117 x₀ l x hx).trans (Nat.le_add_left _ _)

theorem submoduleBound_96 {α : Type} (x₀ : submoduleInProof_6 α) : ∀ (l : List (submoduleInProof_6 α)), l.length ≤ subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ subalgebraMvPolynomial_2 y + subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l)
    have h1 := submoduleBound_96 x₀ l
    have h2 := oneBound_440 y
    omega

theorem ruleForAllData : ArithmeticRulesCondition := by
  intro T hT k' hk r hr
  have hValueEqZero_15 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hForAllDataIdentity : (r.K T.o).ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition T.k) := submoduleInProof_6.ForAllDataInProof.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hSubmoduleAtom : (submoduleInProof_6.submoduleInProof_45 (submoduleInProof_6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))).ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition T.k) := hForAllDataIdentity
  have hKs := (submoduleInProof_6.forAllData _ _ _).1 hSubmoduleAtom
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have heightLeFinrank : subalgebraMvPolynomial_2 (r.K T.o) ≤ T.k :=
    (sumBound_158 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 (submoduleInProof_6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := heightLeFinrank
  refine ⟨submoduleInProof_6.ForAllDataInProof.mono (arithmeticInProof_350 hk) hS, submoduleInProof_6.ForAllDataInProof.mono (arithmeticInProof_350 hk) hForAllDataIdentity, heightLeFinrank, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := submoduleBound_96 (submoduleInProof_6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition T.k) ∧
        (submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)).ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], submoduleInProof_6.ForAllDataInProof.mono (arithmeticInProof_350 hk) hw'.1, ?_, ?_⟩
    · have h1 := submoduleBound_117 (submoduleInProof_6.atom (Arithmetic.IhCases.c r.ω r.γ)) _ _ hmem
      have h2 : subalgebraMvPolynomial_2 f.P ≤ subalgebraMvPolynomial_2 (f.P ⊓ submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (subalgebraMvPolynomial_2 f.P) (subalgebraMvPolynomial_2 (submoduleInProof_6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end Arithmetic.E.AtomRulesTheory.filterInProof
