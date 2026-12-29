module

public import B0180.Algorithm.ImageProgram

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

theorem completeCommand_wf {setup image : Command}
    (hs : setup.wf 256 2 = true) (hi : image.wf 256 3 = true) :
    (completeCommand setup image).wf 256 0 = true := by
  have hstart : startCommand.wf 256 0 = true := by decide
  have hfinish : writeAnswers.wf 256 0 = true := by decide
  have hrad : scaleRadius.wf 256 1 = true := by decide
  have hgreedy : greedyCommand.wf 256 1 = true := by decide
  have hwork : workingRadius.wf 256 2 = true := by decide
  have hregion : centerRegion.wf 256 2 = true := by decide
  have hrecord : recordCommand.wf 256 2 = true := by decide
  have hread : readRepresentative.wf 256 3 = true := by decide
  have hchart : orbitMapCommand.wf 256 3 = true := by decide
  have hsave : saveAnswer.wf 256 3 = true := by decide
  simp only [completeCommand, correctionCommand, processScales, processScale,
    centerLoop, blockCommand, imageProgram, answerLoop, answerStep, pointImage,
    Command.wf, hstart, hfinish, hrad, hgreedy, hwork, hregion, hrecord,
    hread, hchart, hsave, hs, hi]
  decide

end B0180.Ram
