module
public import P.GaloisPrimeEstimates.PrimeDigitElements.NeZeroElim
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

namespace ZeroHomProdLeProdTheory

abbrev BaseCondition_4 : Type :=
  ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) × expIdentity D G.B₀ × expIdentity D G.MatrixTraceCondition × (Fin G.N → expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀)

def proj (k : ℕ) (hk : k < G.n) : BaseCondition_4 G →+ expIdentity D (G.submoduleInProof_18 k) × ZModCarrier_2 G k × ZModCarrier_3 G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surjectiveProj (k : ℕ) (hk : k < G.n) : Function.Surjective (proj G k hk) := by
  rintro ⟨x, pairIdentity, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin G.n => if h : (i : ℕ) < k then pairIdentity ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have hNeInProof : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne hNeInProof, a.2]
  · funext a
    have hNeInProof : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne hNeInProof, h2, a.2]

theorem indepIffBlank {a : ℕ} (ha : a < G.n) : IsUniformLocal (G.X a) := by
  let f : BaseCondition_4 G →+ expIdentity D (G.submoduleInProof_18 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine G.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype f fun x =>
    ⟨(Function.update (0 : (k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem indepIffValuationIdentity : IsUniformLocal G.R := by
  let f : BaseCondition_4 G →+ expIdentity D G.MatrixTraceCondition :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact G.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem submoduleIdentity_175 {k j : ℕ} (h : j < k) : G.submoduleInProof_84 k j = fun ω => lieLeNorm b (G.X j ω) := by
  rw [BasisPrimesNeZeroData.submoduleInProof_84, if_pos h]

theorem submoduleEqFactorialBound {k j : ℕ} (h : ¬ j < k) : G.submoduleInProof_84 k j = G.factorialBound j := by
  rw [BasisPrimesNeZeroData.submoduleInProof_84, if_neg h]

theorem submoduleIdentity_109 (c₀ : ℤ) {k j : ℕ} (h : j < k) : G.submoduleInProof_97 c₀ k j = fun ω => lieLeNorm b (G.X j ω) := by
  rw [BasisPrimesNeZeroData.submoduleInProof_97, if_pos h]

theorem submoduleEqSmall_2 (c₀ : ℤ) {k j : ℕ} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.submoduleInProof_97 c₀ k j = G.small (G.submoduleInProof_73 c₀) j := by
  rw [BasisPrimesNeZeroData.submoduleInProof_97, if_neg h, if_neg h']

theorem submoduleIdentity_35 (c₀ : ℤ) {k : ℕ} (h : ¬ G.n < k) : G.submoduleInProof_97 c₀ k G.n = fun ω => lieLeNorm b (G.R ω) := by
  rw [BasisPrimesNeZeroData.submoduleInProof_97, if_neg h, if_pos rfl]

theorem inlIdentity_52 {k : ℕ} (a : Fin k) : submoduleZMod_28 G k (.inl a) = G.X a := by
  funext ω
  show expIdentity_2 b (G.submoduleInProof_18 a) (G.submoduleInProof_84 k a ω) = G.X a ω
  rw [submoduleIdentity_175 G a.2]
  exact zModIdentity_2 b _

theorem inlIdentity_57 (c₀ : ℤ) {k : ℕ} (a : Fin k) : submoduleZMod_32 G c₀ k (.inl a) = G.X a := by
  funext ω
  show expIdentity_2 b (G.submoduleInProof_18 a) (G.submoduleInProof_97 c₀ k a ω) = G.X a ω
  rw [submoduleIdentity_109 G c₀ a.2]
  exact zModIdentity_2 b _

theorem expIdentityGt_14 {Γ : Type} {q : ℕ} {V : MixedSampleSpace → 𝓞 L} {Z : MixedSampleSpace → Γ} (h : IsDeterminedBy V Z) :
    IsDeterminedBy (fun ω => expIdentity_2 b q (V ω)) Z :=
  fun ω ω' e => by simp only [h ω ω' e]

theorem expIdentityGt_15 {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : MixedSampleSpace → 𝓞 L}
    (hV : IsUniformLocal (fun ω => expIdentity_2 b q (V ω))) : IsUniformLocal (fun ω => expIdentity_2 b q' (V ω)) := by
  subst h
  exact hV

theorem expIdentityIdentity_16 {q q' : ℕ} (h : q = q') (t : 𝓞 L) : lieLeNorm b (expIdentity_2 b q t) = lieLeNorm b (expIdentity_2 b q' t) := by
  subst h
  rfl

theorem submoduleInProof_392 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsDeterminedBy (G.submoduleInProof_84 k (k + 1 + j)) (high G k) := by
  have hj := j.2
  rw [submoduleEqFactorialBound G (by omega)]
  intro ω ω' e
  refine G.factorialBoundGt_2 (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem submoduleInProof_471 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsDeterminedBy (G.submoduleInProof_97 c₀ k (k + 1 + j)) (high G k) := by
  have hj := j.2
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, submoduleIdentity_35 G c₀ (by omega)]
    intro ω ω' e
    show lieLeNorm b (G.R ω) = lieLeNorm b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [submoduleEqSmall_2 G c₀ (by omega) ht]
    intro ω ω' e
    refine G.smallGt c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem mulPos_5 : 0 < G.S * G.u * G.B₀ * G.MatrixTraceCondition :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.valuePos_25)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem submoduleLeMul_2 (i : ℕ) : G.submoduleInProof_18 i ≤ G.S * G.u * G.B₀ * G.MatrixTraceCondition := by
  have h1 : (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega
  show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀ ≤
    (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e * G.B₀ * G.MatrixTraceCondition
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem mulBoundInProof_248 : G.B₀ * G.MatrixTraceCondition ≤ G.S * G.u * G.B₀ * G.MatrixTraceCondition := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.MatrixTraceCondition = 1 * 1 * G.B₀ * G.MatrixTraceCondition := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) le_rfl

theorem expIdentityLeCard_13 (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → expIdentity D (G.submoduleInProof_18 a.1)) ≤
      (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (expIdentity D (G.submoduleInProof_18 a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ => by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (submoduleLeMul_2 G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem univLeM :
    Fintype.card (expIdentity D G.B₀) * Fintype.card (expIdentity D G.MatrixTraceCondition) ≤ (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (mulBoundInProof_248 G) _

end ZeroHomProdLeProdTheory

theorem posGt_2 {k : ℕ} (hk : k < G.n) : IsUniformLocal (fun ω => (G.X k ω, low G k ω, high G k ω)) :=
  G.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype (ZeroHomProdLeProdTheory.proj G k hk) (ZeroHomProdLeProdTheory.surjectiveProj G k hk))

theorem inlLow {k : ℕ} (hk : k < G.n) (a : Fin k) : IsDeterminedBy (submoduleZMod_28 G k (.inl a)) (low G k) := by
  have ha := a.2
  rw [ZeroHomProdLeProdTheory.inlIdentity_52]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem inlLow_2 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (a : Fin k) :
    IsDeterminedBy (submoduleZMod_32 G c₀ k (.inl a)) (low G k) := by
  have ha := a.2
  rw [ZeroHomProdLeProdTheory.inlIdentity_57]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem inrInProof_9 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) : IsDeterminedBy (submoduleZMod_28 G k (.inr j)) (high G k) := by
  unfold submoduleZMod_28
  exact ZeroHomProdLeProdTheory.expIdentityGt_14 (ZeroHomProdLeProdTheory.submoduleInProof_392 G hk j)

theorem inrInProof_7 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsDeterminedBy (submoduleZMod_32 G c₀ k (.inr j)) (high G k) := by
  unfold submoduleZMod_32
  exact ZeroHomProdLeProdTheory.expIdentityGt_14 (ZeroHomProdLeProdTheory.submoduleInProof_471 G c₀ hk j)

theorem inlIdentitySubmodule {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : IsUniformLocal (submoduleZMod_28 G k γ) := by
  rcases γ with a | j
  · rw [ZeroHomProdLeProdTheory.inlIdentity_52]
    exact ZeroHomProdLeProdTheory.indepIffBlank G (by have := a.2; omega)
  · have hj := j.2
    show IsUniformLocal (fun ω => expIdentity_2 b (G.M (k + 1 + j)) (G.submoduleInProof_84 k (k + 1 + j) ω))
    rw [ZeroHomProdLeProdTheory.submoduleEqFactorialBound G (by omega)]
    exact G.factorialBoundGt (by omega)

theorem inlIdentityUnfold {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    IsUniformLocal (submoduleZMod_32 G c₀ k γ) := by
  rcases γ with a | j
  · rw [ZeroHomProdLeProdTheory.inlIdentity_57]
    exact ZeroHomProdLeProdTheory.indepIffBlank G (by have := a.2; omega)
  · have hj := j.2
    unfold submoduleZMod_32
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine ZeroHomProdLeProdTheory.expIdentityGt_15 (q := G.submoduleInProof_18 (k + 1 + j)) (by simp [elimSubmodule_2, comapDistinct, ht]) ?_
      show IsUniformLocal (fun ω => expIdentity_2 b (G.submoduleInProof_18 (k + 1 + j)) (G.submoduleInProof_97 c₀ k (k + 1 + j) ω))
      rw [ZeroHomProdLeProdTheory.submoduleEqSmall_2 G c₀ (by omega) (by omega)]
      exact G.submoduleGt_9 hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine ZeroHomProdLeProdTheory.expIdentityGt_15 (q :=           G.MatrixTraceCondition) (by simp [elimSubmodule_2, comapDistinct, ht]) ?_
      show IsUniformLocal (fun ω => expIdentity_2 b G.MatrixTraceCondition (G.submoduleInProof_97 c₀ k (k + 1 + j) ω))
      rw [hn, ZeroHomProdLeProdTheory.submoduleIdentity_35 G c₀ (by       omega)]
      simp only [zModIdentity_2]
      exact ZeroHomProdLeProdTheory.indepIffValuationIdentity G

theorem submoduleIdentity_17 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => lieLeNorm b (submoduleZMod_28 G k γ ω)) = G.submoduleInProof_84 k (comapDistinct G k γ) := by
  rcases γ with a | j
  · funext ω
    show lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 a) (G.submoduleInProof_84 k a ω)) = G.submoduleInProof_84 k a ω
    rw [ZeroHomProdLeProdTheory.submoduleIdentity_175 G a.2]
    exact congrArg (lieLeNorm b) (zModIdentity_2 b _)
  · have hj := j.2
    show (fun ω => lieLeNorm b (expIdentity_2 b (G.M (k + 1 + j)) (G.submoduleInProof_84 k (k + 1 + j) ω))) = G.submoduleInProof_84 k (k + 1 + j)
    rw [ZeroHomProdLeProdTheory.submoduleEqFactorialBound G (by omega)]
    exact G.factorialBoundIdentity_2 (by omega)

theorem submoduleIdentity_16 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => lieLeNorm b (submoduleZMod_32 G c₀ k γ ω)) = G.submoduleInProof_97 c₀ k (comapDistinct G k γ) := by
  rcases γ with a | j
  · funext ω
    show lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 a) (G.submoduleInProof_97 c₀ k a ω)) = G.submoduleInProof_97 c₀ k a ω
    rw [ZeroHomProdLeProdTheory.submoduleIdentity_109 G c₀ a.2]
    exact congrArg (lieLeNorm b) (zModIdentity_2 b _)
  · have hj := j.2
    funext ω
    show lieLeNorm b (expIdentity_2 b (elimSubmodule_2 G k (.inr j)) (G.submoduleInProof_97 c₀ k (k + 1 + j) ω)) = G.submoduleInProof_97 c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [ZeroHomProdLeProdTheory.expIdentityIdentity_16 (q' := G.submoduleInProof_18 (k + 1 + j)) (by simp [elimSubmodule_2, ht]),
        ZeroHomProdLeProdTheory.submoduleEqSmall_2 G c₀ (by omega) (by omega)]
      exact congrFun (G.submoduleEqSmall hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [ZeroHomProdLeProdTheory.expIdentityIdentity_16 (q' := G.MatrixTraceCondition)  (by simp [elimSubmodule_2, ht]), hn,
        ZeroHomProdLeProdTheory.submoduleIdentity_35 G c₀ (by omega)]
      exact congrArg (lieLeNorm b) (zModIdentity_2 b (G.R ω))

theorem univLeAdd_2 (k : ℕ) :
    Fintype.card (ZModCarrier_2 G k) ≤ (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (ZeroHomProdLeProdTheory.expIdentityLeCard_13 G (fun i => (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (ZeroHomProdLeProdTheory.mulPos_5 G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

theorem univLeK (k : ℕ) :
    Fintype.card (ZModCarrier_3 G k) ≤ (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ (Fintype.card D * (G.n + 1)) := by
  have hA := ZeroHomProdLeProdTheory.expIdentityLeCard_13 G (fun i => k < (i : ℕ))
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ Fintype.card D := Nat.mul_le_mul hA (ZeroHomProdLeProdTheory.univLeM G)
    _ = (G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        rw [← pow_add, mul_add, mul_one]
    _ ≤ _ := Nat.pow_le_pow_right (ZeroHomProdLeProdTheory.mulPos_5 G) (Nat.mul_le_mul_left _ (by omega))

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory
