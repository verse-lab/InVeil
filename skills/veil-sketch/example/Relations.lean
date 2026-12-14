def panelInitial (_ : Theory station) (x : RG.panel.View station) : Prop :=
  ∀ s, x.hot s = false ∧ x.cold s = false

def exclusiveReading (_ : Theory station) (_ y : RG.panel.View station) : Prop :=
  ∀ s, ¬ (y.hot s = true ∧ y.cold s = true)

def panelFrame (_ : Theory station) (s t : State (FieldAbstractType station)) : Prop :=
  t.hot = s.hot ∧ t.cold = s.cold

def recorderInitial (_ : Theory station) (x : RG.recorder.View station) : Prop :=
  ∀ s, x.sampleHot s = false ∧ x.sampleCold s = false

def captureReading (_ : Theory station) (x y : RG.recorder.View station) : Prop :=
  ∀ s, y.sampleHot s = x.hot s

def recorderFrame (_ : Theory station) (s t : State (FieldAbstractType station)) : Prop :=
  t.sampleHot = s.sampleHot ∧ t.sampleCold = s.sampleCold
