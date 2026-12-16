import P.BombieriLangHeights.SearchProcedures.IsAdmissible

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition_4

open V.SchemeSetting

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem encodeInProof_2 {R S : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) (e : ∀ a x, R a x ↔ S a x) :
    ComputableEncodeBoundCondition S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem notCongr {R S : α → (ℕ → ℂ) → Prop} (h : MvPolynomialIdealCondition_2 R) (e : ∀ a x, R a x ↔ S a x) :
    MvPolynomialIdealCondition_2 S :=
  ⟨encodeInProof_2 h.1 e, encodeInProof_2 h.2 fun a x => not_congr (e a x)⟩

theorem evalIdentity_37 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) (e : ∀ a x, φ a x = ψ a x) : VarNatNegPairCases ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem computablePredInProof_2 {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.to_comp⟩

theorem pureComputablePredGt (dl : PrimcodableComputablePureREPredData) {P : α → Prop} (h : PrimrecPred P) :
    MvPolynomialIdealCondition_2 fun a (_ : ℕ → ℂ) => P a :=
  ⟨dl.pure (computablePredInProof_2 h), dl.pure (computablePredInProof_2 h.not)⟩

theorem toCompComputableGt (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} (h : VarNatNegPairCases φ) (hf : Primrec f) :
    VarNatNegPairCases fun a x => φ (f a) x :=
  tendstoGtCoeff.comp h hf.to_comp Computable.snd

theorem evalIdentityTermGt_2 (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) {n : α → ℕ} (hn : Primrec n) : VarNatNegPairCases fun a (_ : ℕ → ℂ) => (n a : ℂ) := by
  have := tendstoGtCoeff.sum (φ := fun (_ : α × ℕ) (_ : ℕ → ℂ) => ((1 : ℤ) : ℂ)) (tendstoGtCoeff.int (Computable.const 1))
    (Primrec.list_range.comp hn).to_comp
  exact evalIdentity_37 this fun a x => by simp

theorem hTVarGt (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) {T : α → List ℕ} (hT : Primrec T) :
    VarNatNegPairCases fun (p : α × ℕ) x => comapEqValuation (T p.1) x p.2 :=
  tendstoGtCoeff.pick hT.to_comp (tendstoGtCoeff.var Computable.snd)

theorem consToCompGt (cl : PrimcodableComputableVarREPredData) (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) {Q : α → SearchProcedure} (hQ : Primrec Q)
    {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    MvPolynomialIdealCondition_2 fun a x => CharZeroValuationSubringCondition_2 (Q a) (φ a x) fun i => ψ (a, i) x := by
  have hc := tendstoGtCoeff.cons hφ hψ
  have h1 := tendstoGtCoeff.eq (tendstoGtCoeff.val hQ.to_comp hc) (tendstoGtCoeff.int (Computable.const 0))
  have h2 := tendstoGtCoeff.not (tendstoGtCoeff.eq (tendstoGtCoeff.val (cl.deriv.comp (Computable.const 0) hQ.to_comp) hc)
    (tendstoGtCoeff.int (Computable.const 0)))
  exact notCongr (tendstoGtCoeff.and h1 h2) fun a x => by simp [CharZeroValuationSubringCondition_2]

end Arithmetic.SearchHeights.GetDCondition_4
