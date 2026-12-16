module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableCondition
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableComputableCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

abbrev othersInProof_2 := List (List ℕ × ℤ)

namespace othersInProof_2

def aevalIdentity_20 (n : ℕ) (c : othersInProof_2) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

def add (p q : othersInProof_2) : othersInProof_2 := p ++ q

def existsCharZeroIsAlgClosed (p : othersInProof_2) : othersInProof_2 := p.map fun t => (t.1, -t.2)

def intermediateFieldGt (p q : othersInProof_2) : othersInProof_2 := add p (existsCharZeroIsAlgClosed q)

def rangeMax (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

def mul (p q : othersInProof_2) : othersInProof_2 :=
  p.flatMap fun s => q.map fun t => (rangeMax s.1 t.1, s.2 * t.2)

def const (a : ℤ) : othersInProof_2 := [([], a)]

def pow (p : othersInProof_2) : ℕ → othersInProof_2
  | 0 => const 1
  | k + 1 => mul p (pow p k)

def existsArithmeticAbelianHeights (i : ℕ) : othersInProof_2 := [(List.replicate i 0 ++ [1], 1)]

def evalGt_2 (i : ℕ) (p : othersInProof_2) : othersInProof_2 :=
  p.map fun t => ((List.range (max t.1.length (i + 1))).map
    (fun j => if j = i then t.1.getD j 0 - 1 else t.1.getD j 0), t.2 * (t.1.getD i 0 : ℤ))

def trunc (n : ℕ) (p : othersInProof_2) : othersInProof_2 := p.map fun t => (t.1.take n, t.2)

def foldrInProof (l : List (othersInProof_2 × othersInProof_2)) : othersInProof_2 :=
  (l.map fun x => mul x.1 x.2).foldr add []

def evalLtTaylor (lam : List ℤ) : othersInProof_2 :=
  (List.range lam.length).map fun i => (List.replicate i 0 ++ [1], lam.getD i 0)

def flatMapTake (n : ℕ) (lam : List ℤ) (p : othersInProof_2) : othersInProof_2 :=
  p.flatMap fun t => mul [(t.1.take n, t.2)] (pow (evalLtTaylor lam) (t.1.getD n 0))

def filterRange (n : ℕ) (p : othersInProof_2) (e : List ℕ) : ℤ :=
  ((p.filter fun t => (List.range n).all fun i => t.1.getD i 0 == e.getD i 0).map
    Prod.snd).sum

def allFilterRange (n : ℕ) (p q : othersInProof_2) : Bool :=
  (p ++ q).all fun t => filterRange n p t.1 == filterRange n q t.1

def allRange (n : ℕ) (ok : ℕ → Bool) (p : othersInProof_2) : Bool :=
  p.all fun t => (List.range n).all fun i => ok i || t.1.getD i 0 == 0

def size (n : ℕ) (p : othersInProof_2) : ℕ :=
  (p.map fun t => ((t.1.take n).sum + t.2.natAbs)).sum

end othersInProof_2

structure OthersDegreeLeadingOthersData where
  mvPolynomialInProof_60 : List ℤ
  others : List ℕ
  degree : ℕ
  leading : othersInProof_2
  remainder : othersInProof_2
  denominator : othersInProof_2
  othersInProof : List othersInProof_2
  delta : othersInProof_2
  discriminant : othersInProof_2
  normIdentity_2 : othersInProof_2 × othersInProof_2
  intermediateFieldInProof_23 : othersInProof_2 × othersInProof_2 × othersInProof_2 × othersInProof_2
  membership : List (List othersInProof_2)
  naturalInProof_21 : ℕ
  cover : List (List othersInProof_2 × List othersInProof_2)

abbrev othersInProof_4 :=
  List ℤ × List ℕ × ℕ × othersInProof_2 × othersInProof_2 × othersInProof_2 × List othersInProof_2 × othersInProof_2 × othersInProof_2 ×
    (othersInProof_2 × othersInProof_2) × (othersInProof_2 × othersInProof_2 × othersInProof_2 × othersInProof_2) × List (List othersInProof_2) ×
      ℕ × List (List othersInProof_2 × List othersInProof_2)

def OthersDegreeLeadingOthersData.toFunOthers : OthersDegreeLeadingOthersData ≃ othersInProof_4 where
  toFun s := (s.mvPolynomialInProof_60, s.others, s.degree, s.leading, s.remainder, s.denominator,
    s.othersInProof, s.delta, s.discriminant, s.normIdentity_2, s.intermediateFieldInProof_23, s.membership, s.naturalInProof_21,
    s.cover)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable OthersDegreeLeadingOthersData := Primcodable.ofEquiv _ OthersDegreeLeadingOthersData.toFunOthers

instance : Inhabited OthersDegreeLeadingOthersData :=
  ⟨⟨[], [], 0, [], [], [], [], [], [], ([], []), ([], [], [], []), [], 0, []⟩⟩

namespace OthersDegreeLeadingOthersData

variable (n : ℕ) (s : OthersDegreeLeadingOthersData)

open othersInProof_2

def mvPolynomialInProof_165 : othersInProof_2 :=
  add (mul s.leading (pow (existsArithmeticAbelianHeights n) s.degree)) s.remainder

def equations : List othersInProof_2 :=
  s.mvPolynomialInProof_165 n :: (s.others.zip s.othersInProof).map fun x => intermediateFieldGt (mul s.denominator (existsArithmeticAbelianHeights x.1)) x.2

def logGt (i : ℕ) : Bool := i != n && !(s.others.contains i)

def check (ρ : List othersInProof_2) (coreInProof_3 : List othersInProof_2) : Bool :=
  let m := n + 1
  let G := s.mvPolynomialInProof_165 n
  let aevalNeEval := s.equations n
  let logGt_24 := fun i => s.logGt n i || i == n
  s.mvPolynomialInProof_60.length == n && s.others.Nodup && s.others.all (· < n) && 0 < s.degree &&
    s.othersInProof.length == s.others.length &&
    allRange m (s.logGt n) s.leading && allRange m logGt_24 s.remainder &&
    s.remainder.all (fun t => t.1.getD n 0 < s.degree) &&
    allRange m (s.logGt n) s.denominator && s.othersInProof.all (allRange m logGt_24) &&
    allRange m (s.logGt n) s.discriminant &&
    allFilterRange m (add (mul s.normIdentity_2.1 G) (mul s.normIdentity_2.2 (evalGt_2 n G))) s.discriminant &&
    allFilterRange m (mul s.leading s.intermediateFieldInProof_23.1) s.delta &&
    allFilterRange m (mul s.denominator s.intermediateFieldInProof_23.2.1) s.delta &&
    allFilterRange m (mul s.discriminant s.intermediateFieldInProof_23.2.2.1) s.delta &&
    allFilterRange m (mul (mul (evalGt_2 n G) (pow s.denominator s.others.length)) s.intermediateFieldInProof_23.2.2.2) s.delta &&
    s.membership.length == ρ.length &&
    ((ρ.map (trunc n)).zip s.membership).all (fun x => x.2.length == aevalNeEval.length &&
      allFilterRange m (mul s.delta x.1) (foldrInProof (x.2.zip aevalNeEval))) &&
    s.cover.length == aevalNeEval.length &&
    (aevalNeEval.zip s.cover).all (fun x => x.2.1.length == ρ.length && x.2.2.length == coreInProof_3.length &&
      allFilterRange n (mul (pow (flatMapTake n s.mvPolynomialInProof_60 s.delta) s.naturalInProof_21)
              (pow (flatMapTake n s.mvPolynomialInProof_60 x.1) s.naturalInProof_21))
        (add (foldrInProof (x.2.1.zip ρ)) (foldrInProof (x.2.2.zip coreInProof_3))))

def deltaInProof : othersInProof_2 := flatMapTake n s.mvPolynomialInProof_60 s.delta

def size : ℕ :=
  n + 1 + (s.mvPolynomialInProof_60.map Int.natAbs).sum + ((s.delta :: s.equations n).map (othersInProof_2.size (n + 1))).sum

end OthersDegreeLeadingOthersData

abbrev othersInProof_3 := List OthersDegreeLeadingOthersData × List othersInProof_2 × List othersInProof_2 × ℤ

def deltaFoldr (n : ℕ) (ρ : List othersInProof_2) (c : othersInProof_3) : Bool :=
  let deltaInProof_4 := c.1.map (OthersDegreeLeadingOthersData.deltaInProof n)
  c.2.2.2 != 0 && c.2.1.length == ρ.length && c.2.2.1.length == c.1.length &&
    othersInProof_2.allFilterRange n (othersInProof_2.add (othersInProof_2.foldrInProof (c.2.1.zip ρ))
      (othersInProof_2.foldrInProof (c.2.2.1.zip deltaInProof_4))) (othersInProof_2.const c.2.2.2) &&
    (List.range c.1.length).all fun t =>
      ((c.1.getD t default).check n ρ (deltaInProof_4.take t))

def sizeSum (n : ℕ) (c : othersInProof_3) : ℕ := (c.1.map (OthersDegreeLeadingOthersData.size n)).sum + n + 1

def DeltaFoldrLamCondition : Prop :=
  ∀ (n : ℕ) (ρ : List othersInProof_2) (c : othersInProof_3), deltaFoldr n ρ c = true →
    ∃ (V : Fin c.1.length → DependentEqnMvPolynomialDependent (Fin (n + 1))) (lam : Fin c.1.length → Fin n → ℤ),
      (∀ t, (V t).DependentCondition ∧ (V t).CardEqnCondition (sizeSum n c) ∧ ∀ l, |lam t l| ≤ sizeSum n c) ∧
      (∀ t (j : Fin ρ.length), (V t).Δ * rename Fin.castSucc ((ρ.get j).aevalIdentity_20 n) ∈
        Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin n → K),
        (∀ j : Fin ρ.length, aeval x ((ρ.get j).aevalIdentity_20 n) = 0) →
        ∃ t, (∀ i, aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) ((V t).eqn i) = 0) ∧
          aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) (V t).Δ ≠ 0

def DeltaFoldrCondition : Prop :=
  ∀ (n : ℕ) (ρ : List othersInProof_2), ∃ c : othersInProof_3, deltaFoldr n ρ c = true

def ComputableDeltaFoldrCondition : Prop :=
  Computable (fun x : ℕ × List othersInProof_2 × othersInProof_3 => deltaFoldr x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × othersInProof_3 => sizeSum x.1 x.2)


def AevalIdentityCondition_4 : Prop :=
  (∀ (n : ℕ) (p q : othersInProof_2), (othersInProof_2.add p q).aevalIdentity_20 n = p.aevalIdentity_20 n + q.aevalIdentity_20 n) ∧
  (∀ (n : ℕ) (p q : othersInProof_2), (othersInProof_2.intermediateFieldGt p q).aevalIdentity_20 n = p.aevalIdentity_20 n - q.aevalIdentity_20 n) ∧
  (∀ (n : ℕ) (p q : othersInProof_2), (othersInProof_2.mul p q).aevalIdentity_20 n = p.aevalIdentity_20 n * q.aevalIdentity_20 n) ∧
  (∀ (n : ℕ) (p : othersInProof_2) (k : ℕ), (othersInProof_2.pow p k).aevalIdentity_20 n = p.aevalIdentity_20 n ^ k) ∧
  (∀ (n : ℕ) (a : ℤ), (othersInProof_2.const a).aevalIdentity_20 n = C a) ∧
  (∀ (n i : ℕ) (hi : i < n), (othersInProof_2.existsArithmeticAbelianHeights i).aevalIdentity_20 n = X ⟨i, hi⟩) ∧
  (∀ (n i : ℕ) (hi : i < n) (p : othersInProof_2),
    (othersInProof_2.evalGt_2 i p).aevalIdentity_20 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.aevalIdentity_20 n)) ∧
  (∀ (n : ℕ) (lam : List ℤ) (p : othersInProof_2), lam.length = n →
    (othersInProof_2.flatMapTake n lam p).aevalIdentity_20 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.aevalIdentity_20 (n + 1))) ∧
  (∀ (n : ℕ) (p : othersInProof_2), (othersInProof_2.trunc n p).aevalIdentity_20 (n + 1) = rename Fin.castSucc (p.aevalIdentity_20 n)) ∧
  (∀ (n : ℕ) (l : List (othersInProof_2 × othersInProof_2)),
    (othersInProof_2.foldrInProof l).aevalIdentity_20 n = (l.map fun x => x.1.aevalIdentity_20 n * x.2.aevalIdentity_20 n).sum) ∧
  (∀ (n : ℕ) (p q : othersInProof_2), othersInProof_2.allFilterRange n p q = true ↔ p.aevalIdentity_20 n = q.aevalIdentity_20 n) ∧
  (∀ (n : ℕ) (ok : ℕ → Bool) (p : othersInProof_2), othersInProof_2.allRange n ok p = true →
    ∀ v ∈ (p.aevalIdentity_20 n).vars, ok v = true) ∧
  (∀ (n : ℕ) (p : othersInProof_2), (p.aevalIdentity_20 n).totalDegree ≤ othersInProof_2.size n p ∧
    ∀ a, |(p.aevalIdentity_20 n).coeff a| ≤ othersInProof_2.size n p) ∧
  (∀ (n : ℕ) (i : Fin n) (d : ℕ) (p : othersInProof_2), 0 < d → (∀ t ∈ p, t.1.getD i 0 < d) →
    (p.aevalIdentity_20 n).degreeOf i < d)

def OthersCondition_2 : Prop := AevalIdentityCondition_4 → DeltaFoldrLamCondition

def ComputableConstCondition : Prop :=
  Computable₂ othersInProof_2.add ∧ Computable othersInProof_2.existsCharZeroIsAlgClosed ∧ Computable₂ othersInProof_2.mul ∧
  Computable₂ othersInProof_2.pow ∧ Computable othersInProof_2.const ∧ Computable othersInProof_2.existsArithmeticAbelianHeights ∧
  Computable₂ othersInProof_2.evalGt_2 ∧ Computable₂ othersInProof_2.trunc ∧ Computable othersInProof_2.foldrInProof ∧
  Computable (fun x : ℕ × List ℤ × othersInProof_2 => othersInProof_2.flatMapTake x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × othersInProof_2 × othersInProof_2 => othersInProof_2.allFilterRange x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × List ℕ × othersInProof_2 =>
    othersInProof_2.allRange x.1 (fun i => !(x.2.1.contains i)) x.2.2) ∧
  Computable₂ othersInProof_2.size

def OthersCondition : Prop := ComputableConstCondition → ComputableDeltaFoldrCondition

def MvPolynomialRenameCondition_3 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    CardTotalDegreeCondition ρ s →
    ∃ (V : Fin (m s) → DependentEqnMvPolynomialDependent (Option ι)) (c : Fin (m s) → ι → ℤ),
      (∀ t, (V t).DependentCondition ∧ (V t).CardEqnCondition (s' s) ∧ ∀ l, |c t l| ≤ s' s) ∧
      (∀ t j, (V t).Δ * rename some (ρ j) ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x)
            ((V t).eqn i) = 0) ∧
          aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x) (V t).Δ ≠ 0

def ComputableCondition_124 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ MvPolynomialRenameCondition_3 m s'

def ComputableConditionCondition_21 : Prop :=
  DeltaFoldrLamCondition → DeltaFoldrCondition → ComputableDeltaFoldrCondition → ComputableCondition_124

def MvPolynomialTotalDegreeCondition_28 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N k n : ℕ), CardTotalDegreeCondition ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, Arithmetic.intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 8) →
      (∀ j, eval z (ρ j) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z D ∣ M →
      Arithmetic.intLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.submoduleDep p _ _ 1 k ∧
          R ∈ ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.submoduleDep p _ _ 1 k ∧
          P ∈ ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.submoduleDep p _ _ τ γ ∧
          ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) _
            (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S]
            (x : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.Pt p ι S),
            (∀ j, aeval x (ρ j) = 0) → IsUnit ((aeval x D).coeff 0) →
            ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) _ x P =
              ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) _ x
                (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.grpOver p _ _ (X u) * R)) →
      Arithmetic.intLogHeight (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def ComputableCondition_65 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ MvPolynomialTotalDegreeCondition_28 J₀

def ComputableConditionCondition_16 : Prop :=
  ComputableCondition_114 → ComputableCondition_124 → ComputableCondition_65

end Arithmetic.AbelianHeights
