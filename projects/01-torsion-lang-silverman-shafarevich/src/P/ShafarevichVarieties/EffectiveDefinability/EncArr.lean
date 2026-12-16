import P.ShafarevichVarieties.EffectiveDefinability.IsSaturated

set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.subalgebraInProof_5
open MvPolynomial
class subalgebraEnd_2 (T : Type) where
  cd : T → ℕ
  inj : Function.Injective cd
open subalgebraEnd_2
instance : subalgebraEnd_2 Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
instance : subalgebraEnd_2 ℕ := ⟨id, fun _ _ h => h⟩
instance : subalgebraEnd_2 ℤ := ⟨Encodable.encode, Encodable.encode_injective⟩
instance (n : ℕ) : subalgebraEnd_2 (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance (T : Type) [subalgebraEnd_2 T] : subalgebraEnd_2 (Option T) := ⟨fun o => Encodable.encode (o.map cd), Encodable.encode_injective.comp (Option.map_injective inj)⟩
instance (S T : Type) [subalgebraEnd_2 S] [subalgebraEnd_2 T] : subalgebraEnd_2 (S × T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.prodMap inj)⟩
instance (S T : Type) [subalgebraEnd_2 S] [subalgebraEnd_2 T] : subalgebraEnd_2 (S ⊕ T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.sumMap inj)⟩
instance (n : ℕ) (T : Type) [subalgebraEnd_2 T] : subalgebraEnd_2 (Fin n → T) := ⟨fun x => Encodable.encode (List.ofFn (cd ∘ x)), fun _ _ h => inj.comp_left (List.ofFn_injective (Encodable.encode_injective h))⟩
def normLeBoundedContinuousFunction (t u : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then t (n / 2) else u (n / 2)
structure NatPrimrecPredNotEncData where
  G : (ℕ → (ℕ → ℂ) → Prop) → Prop
  add : G fun _ t => t 0 = t 1 + t 2
  mul : G fun _ t => t 0 = t 1 * t 2
  nat : ∀ p, PrimrecPred p → G fun k _ => p k
  not : ∀ P, G P → G fun k t => ¬ P k t
  and : ∀ P Q, G P → G Q → G fun k t => P k t ∧ Q k t
  supportEqAlgebraMap : ∀ P (g : ℕ → ℕ) (v : ℕ → ℕ → ℕ), G P → Primrec g → Primrec₂ v → G fun k t => P (g k) (t ∘ v k)
  logHeightBound : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ n < b k, P (k.pair n) t
  all : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P k (normLeBoundedContinuousFunction t u)
  search : ∀ P, G P → (∀ k t, ∃ N, P (Nat.pair k N) t) → ∃ g : ℕ → ℕ, Computable g ∧ ∀ k t, ∃ N ≤ g k, P (Nat.pair k N) t
def EncArrCondition : Prop := Nonempty NatPrimrecPredNotEncData
def EncArrCondition_2 : Prop := EffectiveDefinability.ValuationConditionPairCondition → EncArrCondition
structure EncArrTopEncData where
  L : NatPrimrecPredNotEncData
  α : Type
  enc : α → ℕ
  arr : α → ℕ → ℂ
abbrev top (L : NatPrimrecPredNotEncData) : EncArrTopEncData := ⟨L, ℕ × (ℕ → ℂ), Prod.fst, Prod.snd⟩
section
variable (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)]
abbrev EncArrTopEncData.ixImpl : EncArrTopEncData := ⟨Γ.L, Σ a, ι a, fun z => (Γ.enc z.1).pair (cd z.2), fun z => Γ.arr z.1⟩
abbrev EncArrTopEncData.comapIffValuation_3 : EncArrTopEncData := ⟨Γ.L, Σ a, ι a → ℂ, fun z => Γ.enc z.1, fun z => normLeBoundedContinuousFunction (Γ.arr z.1) (Function.extend cd z.2 0)⟩
def MatrixPderivGtNotAndCases (P : Γ.α → Prop) : Prop := ∃ P', Γ.L.G P' ∧ ∀ a, P a ↔ P' (Γ.enc a) (Γ.arr a)
def matrixInProof_24 (F : Γ.α → ℂ) : Prop := MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 fun _ => Unit) fun z => z.2 () = F z.1
def PrimrecPrimrecRelCondition : Prop := ∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i : ι a, cd i < b (Γ.enc a)) ∧ ∀ n, m (Γ.enc a) n ↔ ∃ i : ι a, cd i = n
variable {ι}
def Dt (v : ∀ a, ι a) : Prop := ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, cd (v a) = g (Γ.enc a)
abbrev PrimrecPredEncCondition (v : Γ.α → ℕ) : Prop := Dt Γ v
def PrImpl (p : Γ.α → Prop) : Prop := ∃ q : ℕ → Prop, PrimrecPred q ∧ ∀ a, p a ↔ q (Γ.enc a)
abbrev MatrixMvPolynomialCondition (x : ∀ a, ι a → ℂ) : Prop := matrixInProof_24 (Γ.ixImpl ι) fun z => x z.1 z.2
abbrev mvPolynomialInProof_2 (S : ∀ a, Set (ι a → ℂ)) : Prop := MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => z.2 ∈ S z.1
def TotalDegreeMatrixCondition (P : ∀ a, MvPolynomial (ι a) ℂ) : Prop := (∃ N, PrimrecPredEncCondition Γ N ∧ ∀ a, (P a).totalDegree ≤ N a) ∧ matrixInProof_24 (Γ.comapIffValuation_3 ι) fun z => eval z.2 (P z.1)
def EncPrimrecCondition (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α) : Prop := Δ.L = Γ.L ∧ PrimrecPredEncCondition Δ (Γ.enc ∘ σ) ∧ ∃ v, Primrec₂ v ∧ ∀ b, Γ.arr (σ b) = Δ.arr b ∘ v (Δ.enc b)
end
def mvPolynomialInProof_42 {ι : Type} [Fintype ι] {N : ℕ} (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * ∏ j, (w j).elim 1 X
def totalDegreeEqElim {ι : Type} [subalgebraEnd_2 ι] (A : ℕ) (i : ι) : ℤ := (Denumerable.ofNat (List ℤ) A).getD (cd i) 0
def SubalgebraEndCondition_5 (Φ : ∀ (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)], Prop) : Prop := ∀ (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)], Φ Γ ι
def SubalgebraEndCondition (Φ : ∀ (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] [∀ a, Fintype (ι a)], Prop) : Prop :=
  ∀ (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] [∀ a, Fintype (ι a)], PrimrecPrimrecRelCondition Γ ι → Φ Γ ι

def SigmaCondition : Prop := SubalgebraEndCondition_5 fun Γ ι => EncPrimrecCondition Γ Γ id ∧ EncPrimrecCondition Γ (Γ.ixImpl ι) Sigma.fst ∧ EncPrimrecCondition Γ (Γ.comapIffValuation_3 ι) Sigma.fst ∧ (Dt (Γ.ixImpl ι) fun z => z.2) ∧ (MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => z.2) ∧
  ∀ Δ σ, EncPrimrecCondition Γ Δ σ → (∀ Θ τ, EncPrimrecCondition Δ Θ τ → EncPrimrecCondition Γ Θ (σ ∘ τ)) ∧ (∀ v : ∀ b, ι (σ b), Dt Δ v → EncPrimrecCondition (Γ.ixImpl ι) Δ fun b => ⟨σ b, v b⟩) ∧
    (EncPrimrecCondition (Γ.comapIffValuation_3 ι) (Δ.comapIffValuation_3 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩) ∧ (∀ P, MatrixPderivGtNotAndCases Γ P → MatrixPderivGtNotAndCases Δ fun b => P (σ b)) ∧ (∀ F, matrixInProof_24 Γ F → matrixInProof_24 Δ fun b => F (σ b)) ∧ (∀ p, PrImpl Γ p → PrImpl Δ fun b => p (σ b)) ∧
    (PrimrecPrimrecRelCondition Γ ι → PrimrecPrimrecRelCondition Δ fun b => ι (σ b)) ∧ (∀ v : ∀ a, ι a, Dt Γ v → Dt Δ fun b => v (σ b)) ∧ ∀ P : ∀ a, MvPolynomial (ι a) ℂ, TotalDegreeMatrixCondition Γ P → TotalDegreeMatrixCondition Δ fun b => P (σ b)
def SubalgebraCondition_3 : Prop := (∀ Γ P Q, MatrixPderivGtNotAndCases Γ P → (MatrixPderivGtNotAndCases Γ fun a => ¬ P a) ∧ (MatrixPderivGtNotAndCases Γ Q → MatrixPderivGtNotAndCases Γ fun a => P a ∧ Q a)) ∧ (∀ Γ p, PrImpl Γ p → MatrixPderivGtNotAndCases Γ p) ∧ SubalgebraEndCondition fun Γ ι =>
  (∀ P : ∀ a, ι a → Prop, (MatrixPderivGtNotAndCases (Γ.ixImpl ι) fun z => P z.1 z.2) → MatrixPderivGtNotAndCases Γ fun a => ∀ i, P a i) ∧ ∀ P : ∀ a, (ι a → ℂ) → Prop, (MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => P z.1 z.2) →
    (MatrixPderivGtNotAndCases Γ fun a => ∀ x, P a x) ∧ ∀ x, MatrixMvPolynomialCondition Γ x → MatrixPderivGtNotAndCases Γ fun a => P a (x a)
def SubalgebraEndCondition_2 : Prop := SubalgebraEndCondition_5 fun Γ ι => ∀ (κ : Γ.α → Type) [∀ a, subalgebraEnd_2 (κ a)] (n : Γ.α → ℕ), PrimrecPrimrecRelCondition Γ (fun _ => Unit) ∧ (PrimrecPredEncCondition Γ n → PrimrecPrimrecRelCondition Γ fun a => Fin (n a)) ∧
  (PrimrecPrimrecRelCondition Γ ι → (PrimrecPrimrecRelCondition Γ fun a => Option (ι a)) ∧ (PrimrecPredEncCondition Γ n → PrimrecPrimrecRelCondition Γ fun a => Fin (n a) → ι a) ∧ (PrimrecPrimrecRelCondition Γ κ → (PrimrecPrimrecRelCondition Γ fun a => ι a × κ a) ∧ PrimrecPrimrecRelCondition Γ fun a => ι a ⊕ κ a)) ∧
  (∀ v : ∀ a, Fin (n a), Dt Γ v ↔ PrimrecPredEncCondition Γ fun a => (v a).1) ∧ (∀ v : ∀ a, ι a × κ a, Dt Γ v ↔ (Dt Γ fun a => (v a).1) ∧ Dt Γ fun a => (v a).2) ∧
  (∀ (w : ∀ a, Fin (n a) → ι a) i, Dt Γ w → Dt Γ i → Dt Γ fun a => w a (i a)) ∧ (∀ v : ∀ a, ι a, Dt Γ v → (Dt Γ fun a => some (v a)) ∧ (Dt Γ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ (Dt Γ fun a => (.inr (v a) : κ a ⊕ ι a)) ∧ (∀ v', Dt Γ v' → PrImpl Γ fun a => v a = v' a) ∧
    ∀ A, PrimrecPredEncCondition Γ A → Dt Γ fun a => totalDegreeEqElim (A a) (v a)) ∧ Dt Γ fun a => (none : Option (ι a))
def PrimrecPrimrecRelCondition_2 : Prop := (∀ (Γ : EncArrTopEncData) u v, PrimrecPredEncCondition Γ u → PrimrecPredEncCondition Γ v → (∀ g : ℕ → ℕ → ℕ, Primrec₂ g → PrimrecPredEncCondition Γ fun a => g (u a) (v a)) ∧ (PrimrecPredEncCondition Γ fun a => u a ^ v a) ∧ (Dt Γ fun a => (u a : ℤ)) ∧
    ∀ p, PrimrecRel p → PrImpl Γ fun a => p (u a) (v a)) ∧ (∀ (Γ : EncArrTopEncData) (z : Γ.α → ℤ), Dt Γ z → PrimrecPredEncCondition Γ fun a => (z a).natAbs) ∧
  (∀ Γ p q, PrImpl Γ p → (PrImpl Γ fun a => ¬ p a) ∧ (PrImpl Γ q → PrImpl Γ fun a => p a ∧ q a) ∧ ∀ [DecidablePred p], PrimrecPredEncCondition Γ fun a => if p a then 1 else 0) ∧ (∀ Γ, PrimrecPredEncCondition Γ Γ.enc) ∧ SubalgebraEndCondition fun Γ ι =>
    (∀ g : ∀ a, ι a → ℕ, (PrimrecPredEncCondition (Γ.ixImpl ι) fun z => g z.1 z.2) → PrimrecPredEncCondition Γ fun a => ∑ i, g a i) ∧ ∀ p : ∀ a, ι a → Prop, (PrImpl (Γ.ixImpl ι) fun z => p z.1 z.2) → PrImpl Γ fun a => ∀ i, p a i
def MatrixCondition_43 : Prop := (∀ Γ F G, matrixInProof_24 Γ F → matrixInProof_24 Γ G → (MatrixPderivGtNotAndCases Γ fun a => F a = G a) ∧ (matrixInProof_24 Γ fun a => F a + G a) ∧ (matrixInProof_24 Γ fun a => F a * G a) ∧ (matrixInProof_24 Γ fun a => F a - G a) ∧
    (∀ n, PrimrecPredEncCondition Γ n → matrixInProof_24 Γ fun a => F a ^ n a) ∧ ∀ p [DecidablePred p], MatrixPderivGtNotAndCases Γ p → matrixInProof_24 Γ fun a => if p a then F a else G a) ∧ (∀ (Γ : EncArrTopEncData) (z : Γ.α → ℤ), Dt Γ z → matrixInProof_24 Γ fun a => z a) ∧
  (∀ (Γ : EncArrTopEncData) n, PrimrecPredEncCondition Γ n → matrixInProof_24 Γ fun a => Γ.arr a (n a)) ∧ SubalgebraEndCondition fun Γ ι => ∀ x : ∀ a, ι a → ℂ, MatrixMvPolynomialCondition Γ x → (matrixInProof_24 Γ fun a => ∑ i, x a i) ∧ (matrixInProof_24 Γ fun a => ∏ i, x a i) ∧ (MatrixMvPolynomialCondition Γ fun a (o : Option (ι a)) => o.elim 1 (x a)) ∧
    (∀ (κ : Γ.α → Type) [∀ a, subalgebraEnd_2 (κ a)] (y : ∀ a, κ a → ℂ), MatrixMvPolynomialCondition Γ y → MatrixMvPolynomialCondition Γ fun a => Sum.elim (x a) (y a)) ∧
    (∀ F : ∀ a, (ι a → ℂ) → ℂ, (matrixInProof_24 (Γ.comapIffValuation_3 ι) fun z => F z.1 z.2) → matrixInProof_24 Γ fun a => F a (x a)) ∧
      ∀ (φ : ∀ a, (ι a → ℂ) → ι a → ℂ) n, (MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => φ z.1 z.2) → PrimrecPredEncCondition Γ n → MatrixMvPolynomialCondition Γ fun a => (φ a)^[n a] (x a)
def NatAbsCondition_2 : Prop := SubalgebraEndCondition fun Γ ι => ∀ N, PrimrecPredEncCondition Γ N → (∀ P : Γ.α → ℕ → Prop, (MatrixPderivGtNotAndCases (Γ.ixImpl fun _ => ℕ) fun z => P z.1 z.2) → MatrixPderivGtNotAndCases Γ fun a => ∃ n ≤ N a, P a n) ∧
  ∀ P : ∀ a, (ι a → ℤ) → Prop, (MatrixPderivGtNotAndCases (Γ.ixImpl fun _ => ℕ) fun z => P z.1 (totalDegreeEqElim z.2)) → MatrixPderivGtNotAndCases Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ N a) ∧ P a c
def MvPolynomialTotalDegreeCondition_3 : Prop := SubalgebraEndCondition fun Γ ι => (∀ N, PrimrecPredEncCondition Γ N → (∀ a (R : MvPolynomial (ι a) ℂ), R.totalDegree ≤ N a ↔ ∃ c : (Fin (N a) → _) → ℂ, R = mvPolynomialInProof_42 c) ∧
    (∀ c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ, MatrixMvPolynomialCondition Γ c → TotalDegreeMatrixCondition Γ fun a => mvPolynomialInProof_42 (c a)) ∧ ∀ a (T : Set (MvPolynomial (ι a) ℂ)), (∀ A ∈ T, A.totalDegree ≤ N a) →
      ∃ c : (Fin (N a) → Option (ι a)) × (Fin (N a) → Option (ι a)) → ℂ, ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (mvPolynomialInProof_42 fun w' => c (w, w')) = 0) ∧
  ∀ P : ∀ a, MvPolynomial (ι a) ℂ, TotalDegreeMatrixCondition Γ P → (∀ i, Dt Γ i → TotalDegreeMatrixCondition Γ fun a => pderiv (i a) (P a)) ∧ (mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | ∃ m, (P a).coeff m = u ()}) ∧ MatrixPderivGtNotAndCases Γ fun a => Irreducible (P a)
def PrimrecTopCondition : Prop := ∀ (L : NatPrimrecPredNotEncData) (P : ℕ × (ℕ → ℂ) → ℕ → Prop) (b : ℕ → ℕ), Primrec b → (MatrixPderivGtNotAndCases ((top L).ixImpl fun _ => ℕ) fun z => P z.1 z.2) → (∀ a, Monotone (P a) ∧ ∃ N, P a N) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k a, a.1 ≤ b k → P a (G k)

structure SchemeBranchSmoothCurveIntegralData : Prop where
  mor : SigmaCondition
  natInProof : SubalgebraCondition_3
  mulEqPow_2 : SubalgebraEndCondition_2
  num : PrimrecPrimrecRelCondition_2
  matrixGtCoeff : MatrixCondition_43
  bdd : NatAbsCondition_2
  mNePolynomial : MvPolynomialTotalDegreeCondition_3

end EffectiveDefinability.subalgebraInProof_5
