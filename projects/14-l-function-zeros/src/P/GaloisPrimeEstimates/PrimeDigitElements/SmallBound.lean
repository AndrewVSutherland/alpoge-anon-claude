module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity2
public import P.GaloisPrimeEstimates.PrimeDigitElements.Blank

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace RingEquivCongrModEqOfLtTheory

theorem zModIdentity_359 (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) (y : ZMod m) :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← zModIdentity_80 s m m' x y.val hm]
  push_cast
  ring

end RingEquivCongrModEqOfLtTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace BasisPrimesNeZeroData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem factorialBoundGt_4 : ∀ d k, G.n - k = d → k ≤ G.n → IsUniformLocal (fun ω => expIdentity_2 b (G.M k) (G.factorialBound k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM : G.B₀ = G.M G.n := (EquivFunApplyValIntCastTheory.reprEq_2 G).symm
    have h := ExportDependsOnTheory.submoduleIndep (EquivFunApplyValIntCastTheory.indepIffValuationIdentity_2 G)
      (Equiv.piCongrRight fun _ : D => (ZMod.ringEquivCongr hM).toEquiv)
    convert h using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [EquivFunApplyValIntCastTheory.factorialBoundIdentity_4 G ω, EquivFunApplyValIntCastTheory.zModIdentity_118, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hM]; exact ZMod.val_lt _)]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have hknImpl : k < G.n := by omega
    have : NeZero G.s := ⟨(EquivFunApplyValIntCastTheory.valuePos_57 G).ne'⟩
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk : G.s * G.M (k + 1) = G.M k := (EquivFunApplyValIntCastTheory.addEqSum_4 G hknImpl).symm
    have hsh := Indep.mvPolynomialDvdAeval hY (EquivFunApplyValIntCastTheory.indepGtFactorialBound G hknImpl).symm
      (fun x : expIdentity D (G.submoduleInProof_18 k) => Equiv.addRight (fun j => (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := EquivFunApplyValIntCastTheory.submoduleDivisibility G k
    have hA : IsUniformLocal (fun ω => fun j => (((G.X k ω j).val : ℕ) : ZMod G.s)) := by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j => ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        exact ⟨f, funext hf⟩
      have h := IsUniformLocal.comp (EquivFunApplyValIntCastTheory.indepIffBlank G hknImpl) (cardEqFintypeCardCardSubtype _ hf)
      convert h using 1
      funext ω
      funext j
      exact (ZMod.cast_eq_val (G.X k ω j)).symm
    have hMatrixEqRhs := hsh.2.symm.mono
      (ExportDependsOnTheory.dependsOnGt (G.X k) fun x : expIdentity D (G.submoduleInProof_18 k) => fun j => (((x j).val : ℕ) : ZMod G.s))
      (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    have hP := indepIff.2 ⟨hA, hsh.1, hMatrixEqRhs⟩
    have hR := ExportDependsOnTheory.submoduleIndep hP (RingEquivCongrModEqOfLtTheory.expIdentity_43 (D := D) G.s (G.M (k + 1)) (G.M k) hMk)
    convert hR using 1
    funext ω
    funext j
    rw [RingEquivCongrModEqOfLtTheory.expIdentityEqZMod, EquivFunApplyValIntCastTheory.factorialBoundIdentity_3 G hknImpl ω, zModIdentity_2 b,
      show ∀ t, expIdentity_2 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl,
      map_add, Finsupp.add_apply, reprIdentity b, EquivFunApplyValIntCastTheory.reprIdentity_6,
      EquivFunApplyValIntCastTheory.reprEqFactorialBound G (by omega : k + 1 ≤ G.n)]
    exact RingEquivCongrModEqOfLtTheory.zModIdentity_359 G.s (G.M (k + 1)) (G.M k) hMk _ _

theorem factorialBoundGt {k : ℕ} (hk : k ≤ G.n) : IsUniformLocal (fun ω => expIdentity_2 b (G.M k) (G.factorialBound k ω)) :=
  G.factorialBoundGt_4 _ k rfl hk

theorem factorialBoundIdentity_2 {k : ℕ} (hk : k ≤ G.n) : (fun ω => lieLeNorm b (expIdentity_2 b (G.M k) (G.factorialBound k ω))) = G.factorialBound k := by
  funext ω
  exact EquivFunApplyValIntCastTheory.factorialBoundIdentity_5 G hk ω

theorem factorialBoundGt_2 {k : ℕ} (hk : k ≤ G.n) :
    IsDeterminedBy (G.factorialBound k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) :=
  EquivFunApplyValIntCastTheory.factorialBoundGt_2 G hk

theorem factorialBoundLeCard {k : ℕ} (hk : k < G.n) :
    eventProbability (fun ω => G.factorialBound k ω ≠ lieLeNorm b (G.X k ω) + (G.s : 𝓞 L) * G.factorialBound (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have : NeZero G.s := ⟨(EquivFunApplyValIntCastTheory.valuePos_57 G).ne'⟩
  have hY := G.factorialBoundGt (k := k + 1) (by omega)
  have hind : Indep (fun ω => expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω))
      (fun ω => (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) :=
    (EquivFunApplyValIntCastTheory.indepGtFactorialBound G hk).symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      (ExportDependsOnTheory.dependsOnGt (G.X k) fun x : expIdentity D (G.submoduleInProof_18 k) =>
        b.equivFun.symm (fun j => (((x j).val / G.s : ℕ) : ℤ)))
  have hB : ∀ ω, univSup_2 b (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) ≤ G.M (k + 1) / G.u := by
    intro ω
    simp only [univSup_2]
    refine Finset.sup_le fun j _ => ?_
    rw [EquivFunApplyValIntCastTheory.reprIdentity_8, Int.natAbs_natCast]
    have hx : (G.X k ω j).val < G.M (k + 1) * G.u :=
      (ZMod.val_lt (G.X k ω j)).trans_eq (by show G.submoduleInProof_18 k = _; rw [EquivFunApplyValIntCastTheory.submoduleEqAdd_2 G k, mul_comm])
    rw [EquivFunApplyValIntCastTheory.mulIdentity_254 G, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_lt_iff_lt_mul (EquivFunApplyValIntCastTheory.valuePos_113 G)).2 hx).le
  have h := addLeCard_2 b hY hind hB
  have hu : (0 : ℝ) < G.u := by exact_mod_cast EquivFunApplyValIntCastTheory.valuePos_113 G
  have hM0Impl : (0 : ℝ) < G.M (k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : ((G.M (k + 1) / G.u : ℕ) : ℝ) = (G.M (k + 1) : ℝ) / G.u :=
    Nat.cast_div (EquivFunApplyValIntCastTheory.dvdDvdDvd G _) hu.ne'
  refine (ExportDependsOnTheory.propextSubmoduleEq fun ω => ?_).trans_le (h.trans (le_of_eq ?_))
  swap
  · rw [hc, mul_div_assoc, div_right_comm, div_self hM0Impl.ne', mul_one_div]
  rw [ne_eq, ne_eq, b.ext_elem_iff, b.ext_elem_iff]
  refine not_congr (forall_congr' fun j => ?_)
  clear h hind hB hY hc
  have hMk : G.M k = G.s * G.M (k + 1) := EquivFunApplyValIntCastTheory.addEqSum_4 G hk
  have hW : b.repr (lieLeNorm b (G.X k ω) + (G.s : 𝓞 L) * G.factorialBound (k + 1) ω) j =
      (((G.X k ω j).val + G.s * (expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω) j).val : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, reprIdentity b, EquivFunApplyValIntCastTheory.reprIdentity_6,
      EquivFunApplyValIntCastTheory.reprEqFactorialBound G (by omega : k + 1 ≤ G.n)]
    push_cast
    ring
  have h1 : b.repr (G.factorialBound k ω) j = ((((G.X k ω j).val + G.s * (expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω) j).val) % G.M k : ℕ) : ℤ) := by
    rw [EquivFunApplyValIntCastTheory.factorialBoundIdentity_3 G hk ω, reprIdentity b,
      show ∀ t, expIdentity_2 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl, hW,
      Int.cast_natCast, ZMod.val_natCast]
  have e2 : expIdentity_3 b (expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j =
      (((expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ZMod (G.M (k + 1))) := by
    show (expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω) j) + ((b.repr (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j : ℤ) : ZMod (G.M (k + 1))) = _
    rw [EquivFunApplyValIntCastTheory.reprIdentity_8, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : b.repr (lieLeNorm b (expIdentity_3 b (expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))))) j =
      ((((expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω) j).val + (G.X k ω j).val / G.s) % G.M (k + 1) : ℕ) : ℤ) := by
    rw [reprIdentity b, e2, ZMod.val_natCast]
  have h3 : b.repr (lieLeNorm b (expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω)) + (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) j =
      (((expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, reprIdentity b, EquivFunApplyValIntCastTheory.reprIdentity_8]
    push_cast
    ring
  rw [h1, hW, h2, h3, Nat.cast_inj, Nat.cast_inj, ← not_iff_not, ← ne_eq, ← ne_eq,
    RingEquivCongrModEqOfLtTheory.iffModEqOfLtModLt _ _ (Nat.pos_of_ne_zero (NeZero.ne _)),
    RingEquivCongrModEqOfLtTheory.iffModEqOfLtModLt _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), hMk]
  exact RingEquivCongrModEqOfLtTheory.addIff_10 _ _ _ _ (EquivFunApplyValIntCastTheory.valuePos_57 G)

theorem submoduleGt_9 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    IsUniformLocal (fun ω => expIdentity_2 b (G.submoduleInProof_18 k) (G.small (G.submoduleInProof_73 c₀) k ω)) := by
  have h := (Indep.mvPolynomialDvdAeval (EquivFunApplyValIntCastTheory.indepIffBlank G hk) (EquivFunApplyValIntCastTheory.indepSmall G c₀ hk)
    fun y : 𝓞 L => Equiv.addRight (expIdentity_2 b (G.submoduleInProof_18 k) (G.π k * y))).1
  convert h using 1
  funext ω
  rw [EquivFunApplyValIntCastTheory.smallIdentity G _ hk ω, zModIdentity_2 b, expIdentityIdentity b, zModIdentity_2 b]
  rfl

theorem submoduleEqSmall {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    (fun ω => lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 k) (G.small (G.submoduleInProof_73 c₀) k ω))) = G.small (G.submoduleInProof_73 c₀) k := by
  funext ω
  rw [EquivFunApplyValIntCastTheory.smallIdentity G _ hk ω, zModIdentity_2 b]

theorem smallGt (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    IsDeterminedBy (G.small (G.submoduleInProof_73 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) :=
  EquivFunApplyValIntCastTheory.smallGt G c₀ hk

theorem smallBound_2 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    eventProbability (fun ω => G.small (G.submoduleInProof_73 c₀) k ω ≠ lieLeNorm b (G.X k ω) + G.π k * G.small (G.submoduleInProof_73 c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind : Indep (G.X k) (fun ω => G.π k * G.small (G.submoduleInProof_73 c₀) (k + 1) ω) :=
    (EquivFunApplyValIntCastTheory.indepSmall G c₀ hk).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      (ExportDependsOnTheory.dependsOnGt (G.small (G.submoduleInProof_73 c₀) (k + 1)) fun y => G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast EquivFunApplyValIntCastTheory.valuePos_113 G
  have hc1 : 1 ≤ c := G.law.one_le
  have hH := G.hOneLeReal
  obtain ⟨side, hCardBound_12, hSideUnivSup⟩ : ∃ side : ℕ, (∀ ω, univSup_2 b (G.small (G.submoduleInProof_73 c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.realInProof_12 * side * G.u ≤ G.submoduleInProof_18 k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | hgeImpl
    · refine ⟨G.submoduleInProof_18 (k + 1), fun ω => ?_, ?_⟩
      · rw [EquivFunApplyValIntCastTheory.smallIdentity G _ hlt ω]
        exact (univSupLtQ b _).le
      · have e : (G.submoduleInProof_18 k : ℝ) = (G.u : ℝ) * ((G.submoduleInProof_18 (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [EquivFunApplyValIntCastTheory.submoduleIdentity_152 G hlt, EquivFunApplyValIntCastTheory.mulIdentity_254 G]
          push_cast
          ring
        rw [e]
        have h0 : (0 : ℝ) ≤ (G.submoduleInProof_18 (k + 1) : ℝ) * (G.u : ℝ) := by positivity
        calc c ^ 4 * G.realInProof_12 * (G.submoduleInProof_18 (k + 1) : ℝ) * G.u = c ^ 4 * G.realInProof_12 * ((G.submoduleInProof_18 (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.submoduleInProof_18 (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u h0
    · have hknImpl : k + 1 = G.n := by omega
      refine ⟨G.MatrixTraceCondition, fun ω => ?_, ?_⟩
      · rw [hknImpl, EquivFunApplyValIntCastTheory.smallEqTop    G]
        rcases hc with rfl | rfl
        · simp [BasisPrimesNeZeroData.submoduleInProof_73, univSup_2]
        · simp only [BasisPrimesNeZeroData.submoduleInProof_73, Int.cast_one, one_mul]
          exact (univSupLtQ b _).le
      · have e : (G.submoduleInProof_18 k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          rw [EquivFunApplyValIntCastTheory.submoduleEqMul_4 G         hknImpl]
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right G.hRealBound_3 hu.le
  have hB : ∀ ω, univSup_2 b (G.π k * G.small (G.submoduleInProof_73 c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.realInProof_12 * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (univSup_2 b (G.π k * G.small (G.submoduleInProof_73 c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * univSup_2 b (G.small (G.submoduleInProof_73 c₀) (k + 1) ω) :=
          G.law.univSupLeNumberField _ _
      _ ≤ c ^ 3 * G.realInProof_12 * side := by
          have h1 : (univSup_2 b (G.small (G.submoduleInProof_73 c₀) (k + 1) ω) : ℝ) ≤ side := by exact_mod_cast hCardBound_12 ω
          have h2 := G.normLeHeight k
          have h3 : 0 ≤ NumberField.house (G.π k : L) := NumberField.house_nonneg _
          gcongr
  have h := addLeCard_2 b (EquivFunApplyValIntCastTheory.indepIffBlank G hk) hind hB
  refine (ExportDependsOnTheory.propextSubmoduleEq fun ω => ?_).trans_le (h.trans ?_)
  · rw [EquivFunApplyValIntCastTheory.smallIdentity G _ hk ω, expIdentityIdentity b, zModIdentity_2 b]
    rfl
  · have hN : (0 : ℝ) < G.submoduleInProof_18 k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hfl : (⌊c ^ 3 * G.realInProof_12 * side⌋₊ : ℝ) ≤ c ^ 3 * G.realInProof_12 * side := Nat.floor_le (by positivity)
    have hcard : (Fintype.card D : ℝ)      ≤ c := G.law.card_le
    rw [div_le_div_iff₀ hN hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.realInProof_12 * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.realInProof_12 * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard hfl (by   positivity) (by linarith)
      _ = c ^ 4 * G.realInProof_12 * side * G.u := by ring
      _ ≤ G.submoduleInProof_18 k := hSideUnivSup
      _ = 1 * G.submoduleInProof_18 k := by ring

end BasisPrimesNeZeroData
end ZeroFreeHalfPlane.Field
