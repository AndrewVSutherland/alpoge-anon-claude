module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth8
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth5
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap3
public import P.EffectiveHeightBounds.FormHeights.Kappa40

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def ComputableCondition_111 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => maxInProof_31 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def ComputableCondition_110 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => arithmeticRoth_47 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def ComputableCondition_120 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => arithmeticRoth_48 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def ComputableCondition_117 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => kappa40 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def ComputableCondition_112 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => arithmeticRoth_46 (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => arithmeticRoth_49 (fun n d t => A (n, d, t)) n

def AlgebraMapComputableCondition : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (algebraMapInProof : ℕ → ℕ), Computable A → Computable algebraMapInProof →
    Computable fun p : ℕ × ℕ × ℕ => algebraMapInProof_16 (fun n d t => A (n, d, t)) algebraMapInProof p.1 p.2.1 p.2.2

def ComputableConditionCondition_27 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, ManyTermAbcWith A → NumberFieldFinrankCondition_163 A

end Arithmetic.Roth.Subspace
