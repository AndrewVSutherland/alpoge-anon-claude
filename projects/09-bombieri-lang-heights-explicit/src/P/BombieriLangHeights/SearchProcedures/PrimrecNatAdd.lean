import P.BombieriLangHeights.SearchProcedures.AlgebraicIndependentGtDetIdentity

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition

open MvPolynomial V.SchemeSetting V.EffectiveForm

theorem primrecSum {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {g : α → β → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => ((f a).map (g a)).sum := by
  have hh : Primrec₂ fun (a : α) (p : β × ℕ) => g a p.1 + p.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr hf (Primrec.const 0) hh
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem primrecSize : Primrec size :=
  primrecSum Primrec.id
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))

def cardInProof (a : List ℕ × SpacePtsConditionCondition) : ℕ :=
  a.2.2.1.length + a.2.2.2.2.1 + a.1.length + 1 + size a.2.1 + (a.2.2.2.1.map size).sum +
    (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum + a.1.length * a.2.2.2.2.1

theorem primrecCard : Primrec cardInProof := by
  have c1 : Primrec fun a : List ℕ × SpacePtsConditionCondition => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c2 : Primrec fun a : List ℕ × SpacePtsConditionCondition => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have countableAlgebraicNumbers : Primrec fun a : List ℕ × SpacePtsConditionCondition => a.2.2.2.1 := Primrec.fst.comp c2
  have cm : Primrec fun a : List ℕ × SpacePtsConditionCondition => a.2.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp c2)
  have cf : Primrec fun a : List ℕ × SpacePtsConditionCondition => a.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp c2))
  have gam_2 : Primrec fun a : List ℕ × SpacePtsConditionCondition => a.1.length := Primrec.list_length.comp Primrec.fst
  have hQ : Primrec fun a : List ℕ × SpacePtsConditionCondition => (a.2.2.2.1.map size).sum :=
    primrecSum countableAlgebraicNumbers (primrecSize.comp Primrec.snd)
  have hF : Primrec fun a : List ℕ × SpacePtsConditionCondition => (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum :=
    primrecSum cf (Primrec.nat_add.comp (primrecSize.comp (Primrec.fst.comp Primrec.snd))
      (primrecSize.comp (Primrec.snd.comp Primrec.snd)))
  have hD : Primrec fun a : List ℕ × SpacePtsConditionCondition => size a.2.1 := primrecSize.comp (Primrec.fst.comp Primrec.snd)
  unfold cardInProof
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp c1) cm) gam_2)
      (Primrec.const 1)) hD) hQ) hF) (Primrec.nat_mul.comp gam_2 cm)

theorem getDLeSum {α : Type} (l : List α) (d : α) (f : α → ℕ) (hd : f d = 0) (j : ℕ) :
    f (l.getD j d) ≤ (l.map f).sum := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ (not_lt.1 h), hd]
    exact Nat.zero_le _

section Bounds

variable (hB : MvPolynomialBoundedDegreeCondition) {σ : Type}
include hB

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (hB σ σ g g' P 0).1 h hP

theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  have := (hB σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegreeMemMvPolynomial {ι : Type} (s : Finset ι) (v : ι → σ) (m : ℕ) :
    Bounded (s.card * m) (∏ i ∈ s, (X (v i) : MvPolynomial σ ℤ) ^ m) := by
  have hX : ∀ i, Bounded m ((X (v i) : MvPolynomial σ ℤ) ^ m) := fun i => by
    simpa using (hB σ σ 1 1 (X (v i)) 0).2.2.2.2.2.2.2.1 ((hB σ σ 1 1 0 0).2.2.1 (v i)) m
  exact ((hB σ ι m m 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s _ fun i _ => hX i).2

end Bounds

end Arithmetic.SearchHeights.GetDCondition
