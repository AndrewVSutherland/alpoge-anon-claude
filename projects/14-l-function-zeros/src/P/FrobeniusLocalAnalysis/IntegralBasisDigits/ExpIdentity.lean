module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisPrimeEstimates.ResidueCoordinates.SubmoduleExpIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.SetOfOrModModOfDvdTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

def zMod_26 {ι D : Type} (q : ι → ℕ) (a b : ℕ) :
    ((∀ i : ι, expIdentity D (q i)) × ((ι → expIdentity D a) × (ι → expIdentity D b))) ≃
      ((∀ i : ι, expIdentity D (q i)) × ((ι → expIdentity D a) × (ι → expIdentity D b))) where
  toFun z := (fun i => z.1 i - fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  invFun z := (fun i => z.1 i + fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem updateGt {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q : ι → ℕ}
    [∀ i, NeZero (q i)] {a b : ℕ} [NeZero a] [NeZero b] (X : ∀ i, MixedSampleSpace → expIdentity D (q i)) (Dg : ∀ i, MixedSampleSpace → expIdentity D a)
    (H : ∀ i, MixedSampleSpace → expIdentity D b)
    (h : IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => Dg i ω), (fun i : ι => H i ω)))) :
    IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω - fun j => (((Dg i ω j).val : ℕ) : ZMod (q i)))
      (pairVariables (fun ω (i : ι) => Dg i ω) (fun ω (i : ι) => H i ω))) :=
  ExportDependsOnTheory.submoduleIndep h (zMod_26 q a b)

def zMod_3 (a b N : ℕ) (z : ZMod a × ZMod b) : ZMod N := (((z.1.val + a * z.2.val : ℕ)) : ZMod N)

theorem bijectiveZMod_5 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : Function.Bijective (zMod_3 a b N) := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hlt : ∀ z : ZMod a × ZMod b, z.1.val + a * z.2.val < a * b := by
    intro z
    have h1 := ZMod.val_lt z.1
    have h2 := ZMod.val_lt z.2
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ (by omega)
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have hinj : Function.Injective (zMod_3 a b (a * b)) := by
    intro z z' h
    have h' : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := by
      have := congrArg ZMod.val h
      simp only [zMod_3, ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (hlt z), Nat.mod_eq_of_lt (hlt z')] at this
    have hm := congrArg (· % a) h'
    have hd := congrArg (· / a) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at hd
    exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ hd)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

def zMod_88 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : ZMod a × ZMod b ≃ ZMod N :=
  Equiv.ofBijective _ (bijectiveZMod_5 hN)

def expIdentity_151 {ι D : Type} (q : ι → ℕ) {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) :
    ((∀ i : ι, expIdentity D (q i)) × ((ι → expIdentity D a) × (ι → expIdentity D b))) ≃
      ((ι → expIdentity D N) × (∀ i : ι, expIdentity D (q i))) where
  toFun z := (fun i j => zMod_88 hN (z.2.1 i j, z.2.2 i j), z.1)
  invFun y := (y.2, (fun i j => ((zMod_88 hN).symm (y.1 i j)).1, fun i j => ((zMod_88 hN).symm (y.1 i j)).2))
  left_inv z := by ext <;> simp
  right_inv y := by ext <;> simp

def expIdentity_76 {ι D : Type} (q : ι → ℕ) (N : ℕ) :
    ((ι → expIdentity D N) × (∀ i : ι, expIdentity D (q i))) ≃ ((∀ i : ι, expIdentity D (q i)) × (ι → expIdentity D N)) where
  toFun y := (y.2, fun i j => y.1 i j + (((y.2 i j).val : ℕ) : ZMod N))
  invFun z := (fun i j => z.2 i j - (((z.1 i j).val : ℕ) : ZMod N), z.1)
  left_inv y := by ext <;> simp
  right_inv z := by ext <;> simp

theorem expIdentityIdentity_9 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : expIdentity D q) (j : D) : expIdentity_2 b q (lieLeNorm b x) j = x j := by
  rw [ZeroFreeHalfPlane.Field.zModIdentity_2 b x]

theorem qBound_4 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n]
    (x : expIdentity D n) : univSup_2 b (lieLeNorm b x) ≤ n := by
  unfold univSup_2
  refine Finset.sup_le fun j _ => ?_
  rw [ZeroFreeHalfPlane.Field.reprIdentity, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem zModLeCard_3 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Y : MixedSampleSpace → (α : σ) → expIdentity D (N α)} {X' : MixedSampleSpace → (α : σ) → expIdentity D (q α)} (h : IsUniformLocal (pairVariables Y X')) (α : σ) :
    eventProbability (fun o => lieLeNorm b (fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α))) ≠ lieLeNorm b (Y o α) + lieLeNorm b (X' o α)) ≤
      Fintype.card D * q α / N α := by
  obtain ⟨hY0Impl, -, hIndepIff_71⟩ := indepIff.1 h
  have hLamIdentity : IsUniformLocal fun o => Y o α := ((iffCardSubmoduleIndep (E := fun α o => Y o α)).1 hY0Impl).1 α
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep (fun o => Y o α) (fun o => lieLeNorm b (X' o α)) :=
    hIndepIff_71.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := ZeroFreeHalfPlane.Field.addLeCard_2 b hLamIdentity overIndep_2 (B := q α) fun o => qBound_4 b (X' o α)
  have e : ∀ o, expIdentity_3 b (Y o α) (lieLeNorm b (X' o α)) = fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α)) := by
    intro o
    funext j
    simp [expIdentity_3, expIdentity_2, ZeroFreeHalfPlane.Field.reprIdentity]
  simp only [e] at hw
  exact_mod_cast hw

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono (fun o ho => h o ho)

theorem addBound_33 {A B : MixedSampleSpace → Prop} {a c : ℝ} (ha : eventProbability A ≤ a) (hc : eventProbability B ≤ c) :
    eventProbability (fun o => A o ∨ B o) ≤ a + c := by
  have h : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B := by
    simp only [eventProbability, Set.setOf_or]
    exact measureReal_union_le _ _
  linarith

theorem zModIdentity_143 {m N : ℕ} [NeZero N] (hm : m ∣ N) (n : ℕ) :
    ((((n : ZMod N).val : ℕ) : ℤ) : ZMod m) = (n : ZMod m) := by
  rw [Int.cast_natCast, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd n hm

end ArtinLSeries.LocalResolutionData.SetOfOrModModOfDvdTheory

end
