{- |
Module      :  MergeIntStreams
Description :  Merge two sorted streams of integers into a sorted stream

Two producer threads write sorted lists on streams; a merger thread reads
both and writes the merged stream; the main thread collects the result.
The merger holds at most one element from each input at a time.
-}

-- | A finite stream of integers, seen from the writer's side.
type IntStream : 1C
type IntStream = +{More: !Int; IntStream, Done: Close}

-- | Writes the elements of a list on a stream, then closes it.
writeList : [Int] -> IntStream -> ()
writeList []        out = out |> select Done |> close
writeList (x :: xs) out = out |> select More |> send x |> writeList xs

-- | Reads a stream to the end, collecting its elements into a list.
readList : Dual IntStream -> [Int]
readList (&More (?x ; s)) = x :: readList s
readList (&Done Wait)     = []

-- | Copies a stream to the output, then closes the output.
copy : Dual IntStream -> IntStream -1-> ()
copy (&More (?x ; s)) out = out |> select More |> send x |> copy s
copy (&Done Wait)     out = out |> select Done |> close

-- | @holding x s1 s2 out@ merges @x :: s1@ with @s2@, where @x@ is the
-- element last read from @s1@: read the head of @s2@, write the smaller of
-- the two, and keep holding the other.
holding : Int -> Dual IntStream -1-> Dual IntStream -1-> IntStream -1-> ()
holding x s1 (&More (?y ; s2)) out
  | x <= y    =                 out |> select More |> send x |> holding y s2 s1
  | otherwise =                 out |> select More |> send y |> holding x s1 s2
holding x s1 (&Done Wait) out = out |> select More |> send x |> copy s1

-- | Merges two sorted streams into a sorted stream.
merge : Dual IntStream -> Dual IntStream -1-> IntStream -1-> ()
merge (&More (?x ; s1)) s2 out = holding x s1 s2 out
merge (&Done Wait)      s2 out = copy s2 out

-- | Merges two lists through streams, each stage in its own thread.
mergeLists : [Int] -> [Int] -> [Int]
mergeLists xs ys =
  let s1 = forkWith @(Dual IntStream) (writeList xs) in
  let s2 = forkWith @(Dual IntStream) (writeList ys) in
  readList (forkWith @(Dual IntStream) (merge s1 s2))

main : ()
main =
  print @[Int] (mergeLists [1, 4, 6, 9] [2, 3, 7, 10, 11]);
  print @[Int] (mergeLists [1, 1, 5] [1, 5, 5]);
  print @[Int] (mergeLists [] [3, 8]);
  print @[Int] (mergeLists [2, 4] []);
  print @[Int] (mergeLists [] [])
