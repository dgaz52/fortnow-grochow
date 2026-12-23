module

public import Canonization.CircuitWires
public import Canonization.CircuitEvaluation

@[expose] public section

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

/-! ### Section 5e: Polynomial Bounds and `f_SAT_in_DLOGTIMEUniformAC0` -/

theorem satCircuit_maxOut_le (N : ℕ) :
    (satCircuit N).maxOut ≤ 1 * (N + 1) ^ 1 := by
  simp [satCircuit]

/-- The DLOGTIME-uniform `AC^0` circuit family computing `f_SAT`. -/
def satAC0Family : DLOGTIMEUniformAC0Family where
  D := 12
  circuits := satCircuit
  sizeC := satNumTags * 32 ^ 14
  sizeK := 14
  size_le := satCircuit_size_le
  outC := 1
  outK := 1
  maxOut_le := satCircuit_maxOut_le
  K := 2000000
  sizeMachine := satSizeMachine
  maxOutMachine := satMaxOutMachine
  kindTagMachine := satKindTagMachine
  inputPosMachine := satInputPosMachine
  layerMachine := satLayerMachine
  wireMachine := satWireMachine
  valGateMachine := satValGateMachine
  maskGateMachine := satMaskGateMachine
  size_uniform := fun N => (satSize_uniform N).mono (by unfold logSpaceBound; omega)
  maxOut_uniform := fun N => (satMaxOut_uniform N).mono (by unfold logSpaceBound; omega)
  kindTag_uniform := fun N g => (satKindTag_uniform N g).mono (by unfold logSpaceBound; omega)
  inputPos_uniform := fun N g => (satInputPos_uniform N g).mono (by unfold logSpaceBound; omega)
  layer_uniform := fun N g => (satLayer_uniform N g).mono (by unfold logSpaceBound; omega)
  wire_uniform := fun N h g => satWire_uniform N h g
  valGate_uniform := fun N i => (satOutGate_uniform 24 (by decide) N i).mono (by unfold logSpaceBound; omega)
  maskGate_uniform := fun N i => (satOutGate_uniform 25 (by decide) N i).mono (by unfold logSpaceBound; omega)

/-- `f_SAT` is computable by a DLOGTIME-uniform `AC^0` circuit family (depth 12). -/
theorem f_SAT_in_DLOGTIMEUniformAC0 : InDLOGTIMEUniformAC0 f_SAT :=
  ⟨satAC0Family, satCircuit_eval⟩

end Mathproof.FortnowGrochow
