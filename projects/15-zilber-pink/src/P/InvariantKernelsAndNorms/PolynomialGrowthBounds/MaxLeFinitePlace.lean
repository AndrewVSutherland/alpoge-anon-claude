import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SizeBounds.NcardLeNcardElimNoneTheory
open PureShimura
variable {R : ℕ}
theorem impPolynomial {q : ℚ} (h : (subringInProof_5 q).p R) : IsAlgebraicSubringCondition R (q : ℝ) := (pNeNatDegree_3 h).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem idealInProof {D : Dt} (h : (subringInProof_5 D).p R) : D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R :=
  ⟨(submoduleIff_6.1 h).2.1.1, fun i j k => by
    rw [ad, Finset.sum_eq_single i (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
    exact (submoduleIff_6.1 h).2.1.2 i j k⟩
theorem matrixInProof_46 {σ : Type} {P : MvPolynomial σ ℚ} {R' : ℕ} (h : matrixInProof_9 R P) (l : R ≤ R') : matrixInProof_9 R' P := ⟨h.1.trans l, (Za P.coeff).mono h.2 l⟩
theorem maxLeFinitePlace [Sc] {ι : Type} [Fintype ι] (S : EncArrTopEncData) (k : ℕ) (f : ι → ℕ) (h : ∀ x, RelativeInequalityAt S (subringInProof_5 (f x)) k) : matrixInProof_7 S k subringInProof_5 fun C => ∀ x, f x ≤ C :=
  .intro (Finset.univ.sup f) (b := ⟨fun R s => show _ ≤ _ from Finset.sup_le fun x _ => (h x).le R s⟩) fun x => Finset.le_sup (f := f) (Finset.mem_univ x)
end PureShimuraBounds.SizeBounds.NcardLeNcardElimNoneTheory
