module
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries6

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private theorem primrecInProof_67 {σ : Type*} [Primcodable σ] {step : σ → σ} {a : σ → ℕ} {b : σ → ℕ → ℕ}
    {F : ℕ → σ → ℕ} (h0 : ∀ s, F 0 s = a s) (hs : ∀ k s, F (k + 1) s = b s (F k (step s)))
    (hstepImpl : Primrec step) (ha : Primrec a) (hb : Primrec₂ b) : Primrec₂ F := by
  have hitImpl : Primrec fun p : ℕ × σ => step^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (hstepImpl.comp₂ Primrec₂.right)
  have hg : Primrec₂ fun (p : ℕ × σ) (q : ℕ × ℕ) => b (step^[p.1 - (q.1 + 1)] p.2) q.2 :=
    hb.comp₂ (hitImpl.comp₂ ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  have hG := Primrec.nat_rec (ha.comp hitImpl) hg
  have key : ∀ (k : ℕ) (s : σ) (i : ℕ), i ≤ k →
      i.rec (motive := fun _ => ℕ) (a (step^[k] s)) (fun j acc => b (step^[k - (j + 1)] s) acc) =
        F i (step^[k - i] s) := by
    intro k s i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hki : k - i = (k - (i + 1)) + 1 := by omega
      simp only [ih (by omega), hs, hki, Function.iterate_succ_apply']
  refine (hG.comp (Primrec.fst.pair Primrec.snd) Primrec.fst).of_eq fun p => ?_
  rw [key p.1 p.2 p.1 le_rfl, Nat.sub_self, Function.iterate_zero, id]

attribute [local irreducible] corollariesInProof_91 corollariesInProof_36 corollariesInProof_95 corollariesInProof_100 corollariesInProof_102 factorialInProof_8

private theorem primrecDescendedBlowupData : Primrec descendedBlowupData :=
  (primrecInProof_19.comp Primrec.fst).pair ((primrecInProof_15.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_mul.comp Primrec.fst
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

private theorem primrecInProof_88 : Primrec₂ maxDescendedBlowupData_2 :=
  primrecInProof_67 (fun _ => rfl) (fun _ _ => rfl) primrecDescendedBlowupData primrecGt_5
    (Primrec.nat_max.comp₂ (primrecGt_5.comp₂ Primrec₂.left) Primrec₂.right)

private theorem primrecInProof_43 : Primrec₂ maxDescendedBlowupData := by
  have hc : Primrec fun s : ℕ × ℕ × ℕ => corollariesInProof_102 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1) +
      factorialInProof_8 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1 + s.2.1) := by
    have hd := primrecInProof_19.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have hC := primrecInProof_15.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (primrecInProof_14.comp hd hC)
      (primrecFactorial_2.comp hd (Primrec.nat_add.comp hC (Primrec.fst.comp Primrec.snd)))
  refine primrecInProof_67 (b := fun s x => max (corollariesInProof_36 s.1 s.2.1 s.2.2) (x +
      (corollariesInProof_102 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1) +
        factorialInProof_8 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1 + s.2.1))))
    (fun _ => rfl) (fun _ _ => by simp only [maxDescendedBlowupData, Nat.add_assoc]) primrecDescendedBlowupData primrecGt_4
    (Primrec.nat_max.comp₂ (primrecGt_4.comp₂ Primrec₂.left)
      (Primrec.nat_add.comp₂ Primrec₂.right (hc.comp₂ Primrec₂.left)))

private theorem primrecGtAdd_8 : Primrec fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2) :=
  Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem primrecGt_8 : Primrec (fun t : ℕ × ℕ × ℕ => corollariesInProof_24 t.1 t.2.1 t.2.2) :=
  primrecInProof_88.comp Primrec.fst primrecGtAdd_8

theorem primrecGt_7 : Primrec (fun t : ℕ × ℕ × ℕ => corollariesInProof_27 t.1 t.2.1 t.2.2) :=
  primrecInProof_43.comp Primrec.fst primrecGtAdd_8

end Corollaries
