import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace RuleZeroHomTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

theorem zModGt_12 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    IsUniformLocal fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact hZImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem matrixInProof_136 : OrthonormalCondition (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem matrixSingle_5 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p) (hr : r a = 1) :
    OrthonormalCondition (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittVectorSubfieldCarrier p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittVectorSubfieldCarrier p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold OrthonormalCondition
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

theorem matrixEqZMod (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittVectorSubfieldCarrier p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt_12 hZImpl L ha) matrixInProof_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt_12 hZImpl L ha)] at h
  rw [h]
  rfl

theorem matrixIdentity_489 (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (r s : A → WittVectorSubfieldCarrier p) (hw : OrthonormalCondition (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ hZImpl hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem singleIdentity_161 (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : PrimeFieldClosure p} (w : Matrix Unit A (WittVectorSubfieldCarrier p))
    (ha : w () a = 1) (hb : w () b = (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) :
    ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := matrixSingle_5 hab (w ()) ha
  have fr' := matrixSingle_5 (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have hlev : ∀ k, subMembership (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      subMembership (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold subMembership
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.mvPolynomialDvdAeval Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) hZImpl fr hlev
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : WittVectorSubfieldCarrier p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← matrixIdentity_489 F hZImpl _ _ fr, ← sh, matrixIdentity_489 F hZImpl _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → WittVectorSubfieldCarrier p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : WittVectorSubfieldCarrier p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, matrixEqZMod F hZImpl _ (a := a) (by simp)]
  congr 2
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem torSingle (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (PrimeFieldClosure p)ˣ) (w : Matrix Unit A (WittVectorSubfieldCarrier p))
    (ha : w () a = 1) (hb : w () b = (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (u : PrimeFieldClosure p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : MatrixZModCondition W.M} (hN : MatrixSubfieldCondition ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (adjoinRoot D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : OrthonormalCondition (Matrix.of fun (_ : Unit) β => (L β : WittVectorSubfieldCarrier p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : matrixInProof_90 b u (Matrix.of fun (_ : Unit) β => (L β : WittVectorSubfieldCarrier p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [matrixInProof_90, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [matrixInProof_90, L, ha, lb]
    · simp [matrixInProof_90, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : WittVectorSubfieldCarrier p)) d u fr
  rw [sc] at h
  rw [← matrixEqZMod F hZImpl L hL d]
  exact h

end Rule

theorem yIdentity_6 (lim : PrimeSubfieldCondition_2) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : AtTopCondition_2 p x y) (hx' : AtTopCondition_2 p x' y')
    (isOpenMemTarget : ∃ C : ℝ, ∀ᶠ D in atTop, CondSuccCondition (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := isOpenMemTarget
  obtain ⟨c', hc'⟩ := hx'
  have hy' : AtTopCondition_2 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

theorem singleSumEqSingleGt {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)} (hZImpl : IsUniformLocal fun ω α => Z α ω)
    (a : A) : IsUniformLocal fun ω (_ : Unit) => Z a ω := by
  have h := zModGt_12 hZImpl (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

section Dense
variable [NeZero p] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (U : Set ℝ) [W.IsDense]

theorem gamIdentity_28 (hγ : IsWindowRangeWeight p (gam U)) {m o : ℕ} (ho : o < m + 1) {L : MixedSampleSpace → ZMod (p ^ (m + 1))}
    (hL : IsUniformLocal fun ω (_ : Unit) => L ω) :
    S.gramEqDet (gam U) (o + 1) (fun _ : Unit => fun ω => ResidueGeometry.lowDigits p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.gramEqDet (gam U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : IsUniformLocal fun ω (_ : Unit) => ResidueGeometry.lowDigits p (o + 1) (L ω) :=
    polynomialIdentityGt hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.finsuppIdentity_3 hγ hL', S.finsuppIdentity_3 hγ hL, Fin.val_last]
  rw [← S.addIdentityFilterEq (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end RuleZeroHomTheory

end Arithmetic.AllDegreesForm
