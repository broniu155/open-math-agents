import Closed00
import Closed01
import Closed02
import Closed03
import Closed04
import Closed05
import Closed06
import Closed07
import Closed08
import Closed09
import Closed10
import Closed11
import Closed12
namespace P723.Grid.Cert
set_option maxHeartbeats 500000000
set_option maxRecDepth 30000
theorem six_point_exclusion : P723.H1 :=
  Mixed.close_batches (Mixed.previous batch00) (Mixed.previous batch01) (Mixed.previous batch02) (Mixed.previous batch03) (Mixed.previous batch04) batch05 batch06 batch07 batch08 batch09 batch10 batch11 batch12
#print axioms six_point_exclusion
end P723.Grid.Cert
